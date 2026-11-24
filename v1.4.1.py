"""
Happy Bird - a Flappy Bird inspired game.

Controls
    SPACE / UP / W / click ... flap (also starts and restarts the game)
    ENTER .................... start / restart
    P or ESC ................. pause (a 3-2-1 countdown follows when resuming)
    C / LEFT / RIGHT ......... change bird (on the start screen)
    A or the trophy icon ..... achievements page (on the start screen);
                               ESC / BACKSPACE / the back icon returns,
                               mouse wheel, UP / DOWN or dragging scrolls
    M ........................ mute / unmute
    F3 ....................... show FPS
    F11 ...................... toggle fullscreen
    Drag the window edges .... resize freely (minimum 400 x 600)

How scaling works
    The gameplay itself (bird, pipe width, gap, speeds, gravity) is never
    zoomed. A bigger window simply shows more world: the sky and the
    background extend, the ground tiles further, pipes are built tall enough
    to reach past the top of the window and are spawned just beyond the right
    edge so they never pop into view. All UI is centred in the window.

Everything that moves is driven by delta time (60 FPS target, any refresh
rate works), so the game feels identical on 30, 60 or 144 Hz.
"""
import base64
import copy
import math
import random
import json
import os
import struct
import sys
import time
import zlib
from array import array
from collections import Counter, namedtuple
from pathlib import Path

import pygame
from pygame.locals import *

BASE_DIR = Path(__file__).resolve().parent
ASSET_DIR = BASE_DIR / 'assets'
SAVE_PATH = BASE_DIR / 'happybird_save.json'


def asset_path(*parts):
    return str(ASSET_DIR.joinpath(*parts))


# ---------------------------------------------------------------------------
# Tunables
# ---------------------------------------------------------------------------
BASE_SCREEN_WIDTH = 400
BASE_SCREEN_HEIGHT = 600
MIN_WINDOW_WIDTH = BASE_SCREEN_WIDTH
MIN_WINDOW_HEIGHT = BASE_SCREEN_HEIGHT

FPS = 60
MAX_DT = 0.05                 # longest frame the simulation will accept
PHYSICS_STEP = 1 / 120        # sub-step size: keeps collisions exact at any FPS

# Physics (pixels and seconds)
GRAVITY = 2250.0
FLAP_SPEED = 600.0
TERMINAL_SPEED = 1100.0
SCROLL_SPEED = 450.0

# Pipes
PIPE_OVERSCAN = 64            # pipes are built this much taller than the window
PIPE_GAP_START = 150
PIPE_GAP_MIN = 130
PIPE_SPACING = 450            # distance between pipe pairs at the base speed
FIRST_PIPE_LEAD = 700         # distance from the bird to the very first pipe
GAP_TOP_MIN_RATIO = 0.30      # highest gap position, as a share of the play area
GAP_TOP_ABS_MIN = 40
GAP_BOTTOM_MARGIN = 24        # the lower pipe always shows at least this much
MAX_GAP_SHIFT = 170           # max vertical jump between two consecutive gaps
MOVING_PIPES_FROM = 12        # score from which some pipes bob up and down
MOVING_PIPE_AMPLITUDE = 26

# Difficulty ramps up gently, then stays constant
RAMP_SCORE = 40
SPEED_BOOST = 0.24            # +24 % speed at RAMP_SCORE

# Look and feel
BIRD_ANIM_FPS = 15
MAX_BIRD_X = 280
BG_PARALLAX = 0.12            # the skyline moves at 12 % of the ground speed
NIGHT_EVERY = 25              # day <-> night switch, in points
NIGHT_FADE_SECONDS = 2.0
RESIZE_GRACE_SECONDS = 0.6
GAME_OVER_INPUT_DELAY = 0.6
MEDALS = ((40, 'platinum'), (30, 'gold'), (20, 'silver'), (10, 'bronze'))

# Achievements
CLOSE_CALL_PX = 2             # "Ghost Flight": pixels to spare when slipping past a pipe
CLOSE_STREAK_PX = 8           # "The Survivor": what counts as a close call in a row
LAST_SECOND_PX = 6            # "Last Second": a tap this close to the lower pipe
DOOR_TAP_WINDOW = 0.45        # seconds between rapid clicks on a hidden spot

# Hidden "phenomena": rare events during play. kind -> (seconds, weight, draw layer).
# weight 0 = never rolled with the others. Add a kind: one row here, one fx_<kind> method
# below, and an achievement listening to the 'phenomenon' event.
PHENOMENA = {
    'glitch': (0.6, 3, 'screen'), 'distort': (1.4, 3, 'screen'), 'static': (1.4, 2, 'screen'),
    'mystery': (2.6, 2, 'screen'), 'warning': (1.8, 2, 'screen'), 'signal': (4.0, 2, 'screen'),
    'jackpot': (3.0, 0, 'screen'), 'strange': (1.8, 3, 'hud'),
    'disappear': (2.4, 2, 'back'), 'ufo': (5.0, 2, 'back'), 'watcher': (3.6, 2, 'back'),
    'orb': (4.5, 2, 'back'), 'curtain': (4.5, 2, 'back'), 'phantom': (5.0, 1, 'back'),
    'warnsign': (3.5, 2, 'front'), 'visitor': (5.0, 1, 'front'),
}
# The "Other Side" terminal: type a word, press ENTER. (Opened by knocking 3 times on the
# invisible door on the start screen.) Add a code: one entry in a table below.
HIDDEN_SKINS = ('black', 'ghost')              # extra birds, selectable with C once unlocked
SIMPLE_CODES = {                               # word -> reply (each also fires 'code_ok')
    'HAPPY': ['ACCESS GRANTED.', 'YOU WERE EXPECTED.'],
    'XYZZY': ['NOTHING HAPPENS.', 'OR DOES IT?'],
    'FORBIDDEN': ['YOU CROSSED THE LINE.'],
}
PAGE_CODES = {'ROOM': 'room', 'EMPTY': 'empty', 'CREDITS': 'credits', 'ENDING': 'ending'}
OK_PAGE_CODES = {'WHOAMI': 'identity', 'AUTHOR': 'creator', 'TRUTH': 'truth'}    # 'code_ok' + a page
PAGES = {
    'room': ('THE SECRET ROOM', ['YOU WERE NEVER MEANT', 'TO ENTER.', '', 'THE BIRDS KEEP SECRETS:',
                                 'RAVEN   GHOST   MIRROR']),
    'empty': ('THE EMPTY ROOM', []),
    'credits': ('CREDITS', ['HAPPY BIRD', 'A GAME ABOUT FLAPPING', 'THANKS FOR PLAYING', '',
                            'SOMEONE LEFT A MESSAGE:', 'THE END IS A LIE.']),
    'ending': ('THE END', ['YOU REACHED THE END.', 'THANK YOU FOR PLAYING.', '',
                           "BUT THAT WASN'T THE REAL ENDING."]),
    'identity': ('WHO AM I?', ['YOU ARE THE ONE', 'WHO KEEPS FLYING.', 'EVEN AFTER EVERY FALL.']),
    'creator': ('THE CREATOR', ['EVERY WORLD HAS AN AUTHOR.', 'THIS ONE WAS MADE', 'FOR YOU TO FIND.']),
    'truth': ('THE TRUTH', ['THERE IS NO TRUTH.', 'ONLY ANOTHER PIPE.']),
    'door': ('THE FINAL DOOR', ['THE DOOR WAS NEVER LOCKED.', 'YOU WERE ALWAYS INSIDE.']),
    'lie': ('THE END IS A LIE', ['LOOK AGAIN.', '', 'THE BIRD NEVER LEFT.', 'THE PIPES NEVER ENDED.']),
    'dev': ('DEVELOPER NOTE', ['HELLO FROM THE DEVELOPER.', 'THANKS FOR LOOKING UNDER', 'THE HOOD. KEEP FLAPPING!']),
}
PHENOMENON_CHANCE = 0.05      # chance per pipe passed that something strange happens
ULTRA_RARE_ODDS = 100000      # "1 in a Million": 1 in this many frames of play
TOAST_IN, TOAST_HOLD, TOAST_OUT = 0.4, 3.0, 0.4     # unlock banner timing, in seconds

# Sound cues
MILESTONE_EVERY = 10          # a small cue every N points
NEW_BEST_DELAY = 0.4          # NEW BEST sound this long after the medal sound
ACH_SOUND_BY_TIER = {'bronze': 'ach_small', 'silver': 'ach_small',
                     'gold': 'ach_big', 'platinum': 'ach_big'}
EPIC_ACHIEVEMENTS = ('completionist', 'end_is_a_lie')      # these get the big fanfare
PAGE_SOUNDS = {'empty': None, 'ending': 'victory', 'lie': 'victory'}   # others: 'secret'

# Session history (one entry per run, newest first, kept in the save file)
HISTORY_MAX = 100             # runs remembered
HIST_BARS = 30                # bars in the "recent runs" chart
HIST_SUM_H = 118              # height of the summary card
HIST_TOP_H = 70               # height of a run card without achievements
HIST_CAP_H, HIST_ACH_H = 20, 26    # "UNLOCKED" caption, one achievement line
HIST_ACH_MAX = 6              # lines shown per run; the rest becomes "+N MORE"

# Combo system. Everything you may want to tune lives here; COMBO_ENABLED = False
# switches the whole feature off (the classic score is never touched either way).
COMBO_ENABLED = True
BASE_PASS_POINTS = 10         # arcade points for a plain pipe pass
PERFECT_PASS_BONUS = 5        # flat extra points for flying through the middle of the gap
PERFECT_ZONE = 0.22           # "middle" = within this fraction of the gap height from its centre
COMBO_LOST_MIN = 5            # "COMBO LOST" is only shown for streaks at least this long
COMBO_CARD_H = 76             # height of the game-over statistics card
COMBO_FLASH_COLOR = (255, 190, 240)
COMBO_GOLD = (255, 226, 92)   # subtle colour for streaks below the first tier
PERFECT_COLORS = ((200, 248, 255), (84, 208, 250))      # precision bonus: cyan
ComboTier = namedtuple('ComboTier', 'combo mult label top bottom glow burst flash cue')
#                      combo mult label        gradient top      gradient bottom   glow           burst flash cue
COMBO_TIERS = (
    ComboTier(5, 2, 'PERFECT', (255, 244, 160), (244, 178, 44), None, 10, 0, 'combo2'),
    ComboTier(10, 3, 'AMAZING', (255, 252, 200), (255, 146, 36), None, 16, 0, 'combo3'),
    ComboTier(20, 4, 'LEGENDARY', (222, 186, 255), (136, 88, 236), (170, 110, 255), 24, 0, 'combo4'),
    ComboTier(30, 5, 'UNSTOPPABLE', (255, 160, 220), (255, 214, 84), (255, 92, 176), 36, 120, 'combo5'),
)

# Ghost replay (the personal-best flight, replayed as a translucent bird)
GHOST_PATH = SAVE_PATH.with_name('happybird_ghost.json')   # the recording lives next to the save file
REPLAY_VERSION = 1
REPLAY_HZ = 120               # recording rate in samples per second of *gameplay* time (= the physics step)
REPLAY_MAX_SECONDS = 600      # longer flights are not recorded
GHOST_COLORS = (('cyan', (110, 235, 255)), ('blue', (150, 190, 255)),
                ('purple', (196, 150, 255)), ('mint', (140, 255, 200)))
GHOST_OPACITY_STEPS = (10, 20, 30, 40, 50, 60, 70, 80)     # percent; never stronger than the real bird
GHOST_FADE_IN, GHOST_FADE_OUT = 0.35, 0.6
GHOST_TRAIL_EVERY, GHOST_TRAIL_LIFE = 0.07, 0.5
GHOST_FIT_MARGIN = 28         # a recording that would leave the window by more than this is not shown
GHOST_NOTE_COOLDOWN = 4.0
GHOST_NOTE_FROM = 3           # no comparison before this many pipes
GHOST_ROWS = (('enabled', 'GHOST'), ('opacity', 'OPACITY'), ('color', 'COLOR'),
              ('trail', 'PARTICLE TRAIL'), ('glow', 'GLOW'), ('notes', 'COMPARISON ALERTS'))

WHITE = (255, 255, 255)
DARK = (84, 56, 71)
ORANGE = (252, 121, 67)
SAND = (222, 216, 149)


def clamp(value, low, high):
    return max(low, min(high, value))


def lerp(a, b, t):
    return a + (b - a) * t


def lerp_color(a, b, t):
    return tuple(int(lerp(x, y, t)) for x, y in zip(a, b))


def ease_out_cubic(t):
    return 1 - (1 - t) ** 3


def ease_out_back(t):
    c1 = 1.70158
    c3 = c1 + 1
    return 1 + c3 * (t - 1) ** 3 + c1 * (t - 1) ** 2


def ease_out_elastic(t):
    """0 -> 1 with one quick ~20% overshoot that settles by t = 0.6."""
    return 1 - math.exp(-6 * t) * math.cos(11 * t)


# ---------------------------------------------------------------------------
# Save data (best score, chosen bird, mute) - a tiny JSON file next to the game
# ---------------------------------------------------------------------------
class SaveData:
    # 'unlocked' lists the achievement keys earned so far; 'skins_seen' and
    # 'pipes_total' are lifetime counters some achievements need. Old save
    # files without these keys simply get the defaults.
    DEFAULTS = {'best': 0, 'skin': 0, 'muted': False,
                'unlocked': [], 'skins_seen': [], 'pipes_total': 0,
                'stats': {}, 'seen': [], 'secrets': [], 'history': [], 'ghost': {}}

    def __init__(self, path=SAVE_PATH):
        self.path = path
        self.data = copy.deepcopy(self.DEFAULTS)
        try:
            loaded = json.loads(self.path.read_text(encoding='utf-8'))
            for key, default in self.DEFAULTS.items():
                value = loaded.get(key, default)
                if isinstance(value, type(default)):
                    self.data[key] = copy.deepcopy(value)
        except (OSError, ValueError, AttributeError):
            pass

    def __getitem__(self, key):
        return self.data[key]

    def set(self, **values):
        self.data.update(values)
        try:
            self.path.write_text(json.dumps(self.data), encoding='utf-8')
        except OSError:
            pass  # read-only folder: the game simply does not remember


# ---------------------------------------------------------------------------
# Pixel font (5x7), so every piece of text matches the pixel-art look
# ---------------------------------------------------------------------------
GLYPHS = {
    'A': ('.###.', '#...#', '#...#', '#####', '#...#', '#...#', '#...#'),
    'B': ('####.', '#...#', '#...#', '####.', '#...#', '#...#', '####.'),
    'C': ('.###.', '#...#', '#....', '#....', '#....', '#...#', '.###.'),
    'D': ('####.', '#...#', '#...#', '#...#', '#...#', '#...#', '####.'),
    'E': ('#####', '#....', '#....', '####.', '#....', '#....', '#####'),
    'F': ('#####', '#....', '#....', '####.', '#....', '#....', '#....'),
    'G': ('.###.', '#...#', '#....', '#.###', '#...#', '#...#', '.###.'),
    'H': ('#...#', '#...#', '#...#', '#####', '#...#', '#...#', '#...#'),
    'I': ('.###.', '..#..', '..#..', '..#..', '..#..', '..#..', '.###.'),
    'J': ('..###', '...#.', '...#.', '...#.', '...#.', '#..#.', '.##..'),
    'K': ('#...#', '#..#.', '#.#..', '##...', '#.#..', '#..#.', '#...#'),
    'L': ('#....', '#....', '#....', '#....', '#....', '#....', '#####'),
    'M': ('#...#', '##.##', '#.#.#', '#.#.#', '#...#', '#...#', '#...#'),
    'N': ('#...#', '##..#', '#.#.#', '#.#.#', '#..##', '#...#', '#...#'),
    'O': ('.###.', '#...#', '#...#', '#...#', '#...#', '#...#', '.###.'),
    'P': ('####.', '#...#', '#...#', '####.', '#....', '#....', '#....'),
    'Q': ('.###.', '#...#', '#...#', '#...#', '#.#.#', '#..#.', '.##.#'),
    'R': ('####.', '#...#', '#...#', '####.', '#.#..', '#..#.', '#...#'),
    'S': ('.####', '#....', '#....', '.###.', '....#', '....#', '####.'),
    'T': ('#####', '..#..', '..#..', '..#..', '..#..', '..#..', '..#..'),
    'U': ('#...#', '#...#', '#...#', '#...#', '#...#', '#...#', '.###.'),
    'V': ('#...#', '#...#', '#...#', '#...#', '#...#', '.#.#.', '..#..'),
    'W': ('#...#', '#...#', '#...#', '#.#.#', '#.#.#', '##.##', '#...#'),
    'X': ('#...#', '#...#', '.#.#.', '..#..', '.#.#.', '#...#', '#...#'),
    'Y': ('#...#', '#...#', '.#.#.', '..#..', '..#..', '..#..', '..#..'),
    'Z': ('#####', '....#', '...#.', '..#..', '.#...', '#....', '#####'),
    '0': ('.###.', '#...#', '#..##', '#.#.#', '##..#', '#...#', '.###.'),
    '1': ('..#..', '.##..', '..#..', '..#..', '..#..', '..#..', '.###.'),
    '2': ('.###.', '#...#', '....#', '...#.', '..#..', '.#...', '#####'),
    '3': ('#####', '...#.', '..#..', '...#.', '....#', '#...#', '.###.'),
    '4': ('...#.', '..##.', '.#.#.', '#..#.', '#####', '...#.', '...#.'),
    '5': ('#####', '#....', '####.', '....#', '....#', '#...#', '.###.'),
    '6': ('..##.', '.#...', '#....', '####.', '#...#', '#...#', '.###.'),
    '7': ('#####', '....#', '...#.', '..#..', '.#...', '.#...', '.#...'),
    '8': ('.###.', '#...#', '#...#', '.###.', '#...#', '#...#', '.###.'),
    '9': ('.###.', '#...#', '#...#', '.####', '....#', '...#.', '.##..'),
    '-': ('.....', '.....', '.....', '#####', '.....', '.....', '.....'),
    ':': ('.....', '..#..', '..#..', '.....', '..#..', '..#..', '.....'),
    '!': ('..#..', '..#..', '..#..', '..#..', '..#..', '.....', '..#..'),
    '.': ('.....', '.....', '.....', '.....', '.....', '.##..', '.##..'),
    '/': ('....#', '....#', '...#.', '..#..', '.#...', '#....', '#....'),
    "'": ('..#..', '..#..', '.#...', '.....', '.....', '.....', '.....'),
    ',': ('.....', '.....', '.....', '.....', '.##..', '..#..', '.#...'),
    '+': ('.....', '..#..', '..#..', '#####', '..#..', '..#..', '.....'),
    '?': ('.###.', '#...#', '....#', '...#.', '..#..', '.....', '..#..'),
    '>': ('#....', '.#...', '..#..', '...#.', '..#..', '.#...', '#....'),
    '_': ('.....', '.....', '.....', '.....', '.....', '.....', '#####'),
    ' ': ('.....',) * 7,
}


class PixelFont:
    """Renders text from the 5x7 bitmap glyphs at an integer scale."""

    OFFSETS = [(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)]

    def __init__(self):
        self.cache = {}

    def render(self, text, scale=2, fill=WHITE, outline=None, shadow=None, gradient=None):
        text = str(text).upper()
        key = (text, scale, fill, outline, shadow, gradient)
        image = self.cache.get(key)
        if image is not None:
            return image

        pixels = []
        for i, ch in enumerate(text):
            rows = GLYPHS.get(ch, GLYPHS['?'])
            for y, row in enumerate(rows):
                for x, cell in enumerate(row):
                    if cell == '#':
                        pixels.append((i * 6 + x, y))

        glyph_w = max(1, len(text)) * 6 - 1
        pad = scale if outline else 0
        drop = scale if shadow else 0
        image = pygame.Surface((glyph_w * scale + 2 * pad,
                                7 * scale + 2 * pad + drop), pygame.SRCALPHA)

        def put(color, dx, dy, px, py):
            image.fill(color, (px * scale + pad + dx, py * scale + pad + dy, scale, scale))

        if shadow:
            for px, py in pixels:
                if outline:
                    for ox, oy in self.OFFSETS:
                        put(shadow, ox * scale, oy * scale + drop, px, py)
                else:
                    put(shadow, 0, drop, px, py)
        if outline:
            for px, py in pixels:
                for ox, oy in self.OFFSETS:
                    put(outline, ox * scale, oy * scale, px, py)
        for px, py in pixels:
            color = lerp_color(gradient[0], gradient[1], py / 6) if gradient else fill
            put(color, 0, 0, px, py)

        if len(self.cache) > 400:
            self.cache.clear()
        self.cache[key] = image
        return image


# ---------------------------------------------------------------------------
# Audio
# ---------------------------------------------------------------------------
class Audio:
    VOLUMES = {'wing': 0.55, 'point': 0.7, 'hit': 1.0, 'die': 0.9, 'swoosh': 0.6}
    # Extra cues: name -> (file in assets/audio, volume). Loaded from .ogg only
    # (the .wav pack is 24-bit, which older SDL_mixer builds cannot always decode).
    # A missing file is fine: the cue is just silent (or uses FALLBACK).
    EXTRA = {
        'ach_small': ('success-chime', 0.55),
        'ach_big': ('achievement-unlocked', 0.6),
        'victory': ('victory-fanfare', 0.6),
        'medal_bronze': ('coin-collect', 0.6),
        'medal_silver': ('level-up-bells', 0.55),
        'medal_gold': ('rank-up-fanfare', 0.55),
        'medal_platinum': ('ta-da-fanfare', 0.6),
        'new_best': ('xp-gain', 0.55),
        'milestone': ('task-complete-pop', 0.5),
        'power_up': ('power-up-charge', 0.45),
        'night': ('gem-sparkle', 0.35),
        'secret': ('secret-found', 0.55),
        'skin_unlock': ('treasure-chest-reveal', 0.6),
        'jackpot': ('jackpot-win', 0.65),
        # combo cues (only perfect + combo4 need new files; the rest share existing ones)
        'perfect': ('correct-answer-ding', 0.45),
        'combo2': ('task-complete-pop', 0.5),
        'combo3': ('xp-gain', 0.55),
        'combo4': ('level-up-synth', 0.55),
        'combo5': ('achievement-unlocked', 0.6),
    }
    # If a file is missing the cue falls back to the next name (a chain, ending in a synth).
    FALLBACK = {'ach_small': 'achievement', 'ach_big': 'achievement', 'victory': 'achievement',
                'perfect': 'blip', 'combo2': 'milestone', 'combo3': 'ach_small',
                'combo4': 'ach_big', 'combo5': 'ach_big'}

    def __init__(self, muted=False):
        self.muted = muted
        self.sounds = {}
        for name, volume in self.VOLUMES.items():
            self.sounds[name] = self._load(name, volume, ('wav', 'ogg'))
        loaded = {}                                  # one Sound per file, shared by cues
        for name, (stem, volume) in self.EXTRA.items():
            key = (stem, volume)
            if key not in loaded:
                loaded[key] = self._load(stem, volume, ('ogg',))
            self.sounds[name] = loaded[key]
        self.sounds['achievement'] = self._make_chime()
        self.sounds['blip'] = self._make_blip()

    @staticmethod
    def _load(stem, volume, extensions):
        if not pygame.mixer.get_init():
            return None
        for ext in extensions:
            path = ASSET_DIR / 'audio' / f'{stem}.{ext}'
            if path.exists():
                try:
                    sound = pygame.mixer.Sound(str(path))
                    sound.set_volume(volume)
                    return sound
                except pygame.error:
                    pass
        return None

    @staticmethod
    def _make_blip():
        """A very short two-note ping (used if the 'perfect' sound file is missing)."""
        init = pygame.mixer.get_init()
        if not init or init[1] != -16:
            return None
        freq, _, channels = init
        samples = array('h')
        for i in range(int(freq * 0.28)):
            t = i / freq
            level = 0.0
            for hz, start in ((1568.0, 0.0), (2349.0, 0.07)):
                age = t - start
                if age >= 0:
                    level += math.exp(-age * 14) * min(1.0, age * 400) * math.sin(math.tau * hz * age)
            value = int(clamp(level * 0.3, -1.0, 1.0) * 32767)
            for _ in range(channels):
                samples.append(value)
        try:
            sound = pygame.mixer.Sound(buffer=samples.tobytes())
            sound.set_volume(0.4)
            return sound
        except (pygame.error, TypeError, ValueError):
            return None

    @staticmethod
    def _make_chime():
        """A short bell arpeggio (C6 E6 G6 C7), synthesised so it needs no file."""
        init = pygame.mixer.get_init()
        if not init or init[1] != -16:
            return None
        freq, _, channels = init
        notes = ((1046.5, 0.00), (1318.5, 0.09), (1568.0, 0.18), (2093.0, 0.27))
        samples = array('h')
        for i in range(int(freq * 0.85)):
            t = i / freq
            level = 0.0
            for hz, start in notes:
                age = t - start
                if age >= 0:
                    envelope = math.exp(-age * 6.5) * min(1.0, age * 400)
                    level += envelope * (math.sin(math.tau * hz * age)
                                         + 0.3 * math.sin(math.tau * 2 * hz * age))
            value = int(clamp(level * 0.22, -1.0, 1.0) * 32767)
            for _ in range(channels):
                samples.append(value)
        try:
            sound = pygame.mixer.Sound(buffer=samples.tobytes())
            sound.set_volume(0.65)
            return sound
        except (pygame.error, TypeError, ValueError):
            return None

    def play(self, name):
        if self.muted or name is None:
            return
        sound = self.sounds.get(name)
        hops = 0
        while sound is None and hops < 4:            # walk the fallback chain
            name = self.FALLBACK.get(name)
            if name is None:
                return
            sound = self.sounds.get(name)
            hops += 1
        if sound is not None:
            try:
                sound.play()
            except pygame.error:                     # audio trouble must never stop the game
                pass


# ---------------------------------------------------------------------------
# Assets
# ---------------------------------------------------------------------------
def row_groups(image):
    """(first_row, last_row) of every block of non-transparent rows."""
    w, h = image.get_size()
    groups, start = [], None
    for y in range(h):
        filled = any(image.get_at((x, y))[3] > 0 for x in range(w))
        if filled and start is None:
            start = y
        elif not filled and start is not None:
            groups.append((start, y - 1))
            start = None
    if start is not None:
        groups.append((start, h - 1))
    return groups


def detect_pipe_cap_rows(image):
    """Rows (from the top) that belong to the pipe's cap.

    The cap is wider than the body, so the first row whose leftmost pixel is
    transparent is where the plain, stretchable body begins.
    """
    w, h = image.get_size()
    for y in range(h):
        if image.get_at((0, y))[3] == 0:
            return max(1, y)
    return max(1, round(h * 26 / 320))


def dominant_color(image):
    counts = Counter()
    for y in range(image.get_height()):
        for x in range(image.get_width()):
            r, g, b, a = image.get_at((x, y))
            # the body colour: opaque, clearly coloured (not outline or white)
            if a == 255 and max(r, g, b) - min(r, g, b) > 70 and 150 < r + g + b < 700:
                counts[(r, g, b)] += 1
    return counts.most_common(1)[0][0] if counts else (255, 200, 60)


class Skin:
    def __init__(self, name, frames):
        self.name = name
        self.frames = frames
        self.masks = [pygame.mask.from_surface(f) for f in frames]
        self.tops, self.bottoms = [], []
        for frame, mask in zip(frames, self.masks):
            rects = mask.get_bounding_rects()
            self.tops.append(min(r.top for r in rects) if rects else 0)
            self.bottoms.append(max(r.bottom for r in rects) if rects else frame.get_height())
        self.feather = dominant_color(frames[1])
        self.width, self.height = frames[0].get_size()


def make_black_skin(base):
    frames = []
    for frame in base.frames:
        dark = frame.copy()
        dark.fill((70, 70, 92, 255), special_flags=BLEND_RGBA_MULT)
        frames.append(dark)
    skin = Skin('black', frames)
    skin.feather = (60, 60, 80)
    return skin


def make_ghost_skin():
    frames = []
    for arm in (-3, 0, 3):                       # wing up, middle, down
        img = pygame.Surface((34, 24), pygame.SRCALPHA)
        pygame.draw.ellipse(img, DARK, (2, 0, 30, 24))
        for x in (8, 17, 26):                    # wavy hem
            pygame.draw.circle(img, DARK, (x, 20), 5)
        pygame.draw.ellipse(img, (232, 238, 255), (4, 2, 26, 20))
        for x in (8, 17, 26):
            pygame.draw.circle(img, (232, 238, 255), (x, 20), 3)
        pygame.draw.rect(img, (24, 20, 40), (18, 7, 4, 6))
        pygame.draw.rect(img, (24, 20, 40), (25, 7, 4, 6))
        pygame.draw.rect(img, DARK, (5, 10 + arm, 11, 6))
        pygame.draw.rect(img, (196, 204, 234), (6, 11 + arm, 9, 4))
        frames.append(img.convert_alpha())
    skin = Skin('ghost', frames)
    skin.feather = (232, 238, 255)
    return skin


class Assets:
    """Everything loaded from disk, loaded exactly once."""

    SKINS = ('blue', 'red', 'yellow')

    def __init__(self):
        def load(name):
            return pygame.image.load(asset_path('sprites', name))

        self.skins = []
        for name in self.SKINS:
            frames = [load(f'{name}bird-{part}flap.png').convert_alpha()
                      for part in ('up', 'mid', 'down')]
            self.skins.append(Skin(name, frames))
        self.skins.append(make_black_skin(self.skins[0]))       # hidden birds follow the
        self.skins.append(make_ghost_skin())                    # visible ones (see HIDDEN_SKINS)

        # Backgrounds are mirrored once so they tile without a visible seam.
        self.bg, self.sky = {}, {}
        for kind in ('day', 'night'):
            image = load(f'background-{kind}.png').convert()
            wide = pygame.Surface((image.get_width() * 2, image.get_height())).convert()
            wide.blit(image, (0, 0))
            wide.blit(pygame.transform.flip(image, True, False), (image.get_width(), 0))
            self.bg[kind] = wide
            self.sky[kind] = tuple(image.get_at((0, 0)))[:3]
        day = load('background-day.png').convert()
        band = Counter(tuple(day.get_at((x, y)))[:3]
                       for y in range(304, 392) for x in range(day.get_width()))
        self.cloud_color = max((c for c, _ in band.most_common(6)), key=sum)

        self.ground = load('base.png').convert_alpha()      # seamless every 336 px
        self.ground_w, self.ground_h = self.ground.get_size()

        self.pipes = {'green': load('pipe-green.png').convert_alpha(),
                      'red': load('pipe-red.png').convert_alpha()}
        self.pipe_w = self.pipes['green'].get_width()
        self.pipe_cap_rows = detect_pipe_cap_rows(self.pipes['green'])

        # message.png also holds the original "FlappyBird" logo: keep only the
        # "Get Ready" banner and the tap tutorial; the title is drawn in code.
        message = load('message.png').convert_alpha()
        groups = row_groups(message)
        top = groups[1][0] if len(groups) >= 3 else 0
        body = message.subsurface((0, top, message.get_width(), message.get_height() - top)).copy()
        self.get_ready = body.subsurface(body.get_bounding_rect()).copy()

        self.game_over = load('gameover.png').convert_alpha()

        # play-again.png has a lot of transparent padding: crop it first so the
        # size below is the size of the visible button.
        button = load('play-again.png').convert_alpha()
        button = button.subsurface(button.get_bounding_rect()).copy()
        width = 140
        size = (width, round(width * button.get_height() / button.get_width()))
        self.button = pygame.transform.smoothscale(button, size)
        self.button_hover = pygame.transform.smoothscale(button, (int(size[0] * 1.07), int(size[1] * 1.07)))
        self.button_down = pygame.transform.smoothscale(button, (int(size[0] * 0.94), int(size[1] * 0.94)))

        self.numbers = {i: load(f'{i}.png').convert_alpha() for i in range(10)}


class PipeSet:
    def __init__(self, bottom, top):
        self.bottom, self.top = bottom, top
        self.bottom_mask = pygame.mask.from_surface(bottom)
        self.top_mask = pygame.mask.from_surface(top)


class PipeArt:
    """Pipe images and masks, rebuilt whenever the window height changes.

    The cap keeps its original proportions; only the plain body is extended,
    so a pipe always reaches past the top and bottom of the window.
    """

    def __init__(self, assets):
        self.assets = assets
        self.height = 0
        self.sets = {}

    def ensure(self, window_height):
        needed = window_height + PIPE_OVERSCAN
        if needed == self.height:
            return
        self.height = needed
        self.sets = {color: self._build(src, needed) for color, src in self.assets.pipes.items()}

    def _build(self, src, needed):
        w, h = src.get_size()
        cap_rows = self.assets.pipe_cap_rows
        cap = src.subsurface((0, 0, w, cap_rows))
        body_row = src.subsurface((0, (cap_rows + h) // 2, w, 1))
        body = pygame.transform.scale(body_row, (w, max(1, needed - cap_rows)))
        image = pygame.Surface((w, needed), pygame.SRCALPHA)
        image.blit(cap, (0, 0))
        image.blit(body, (0, cap_rows))
        bottom = image.convert_alpha()                       # cap on top
        top = pygame.transform.flip(bottom, False, True)     # cap at the bottom
        return PipeSet(bottom, top)


# ---------------------------------------------------------------------------
# Window
# ---------------------------------------------------------------------------
class Display:
    def __init__(self):
        self.fullscreen = False
        self.windowed_size = (BASE_SCREEN_WIDTH, BASE_SCREEN_HEIGHT)
        pygame.display.set_mode(self.windowed_size, pygame.RESIZABLE)
        pygame.display.set_caption('Happy Bird')
        self.ground_h = 112
        self.sync()

    def sync(self):
        self.surface = pygame.display.get_surface()
        self.width, self.height = self.surface.get_size()

    @property
    def ground_y(self):
        return self.height - self.ground_h

    def resize(self, width, height):
        """Apply a new window size. Returns the previous (width, height)."""
        old = (self.width, self.height)
        if not self.fullscreen:
            new_w = max(MIN_WINDOW_WIDTH, width)
            new_h = max(MIN_WINDOW_HEIGHT, height)
            # pygame 2 resizes the surface by itself; only enforce the minimum.
            if pygame.version.vernum[0] < 2 or (new_w, new_h) != (width, height):
                pygame.display.set_mode((new_w, new_h), pygame.RESIZABLE)
        self.sync()
        return old

    def toggle_fullscreen(self):
        old = (self.width, self.height)
        if not self.fullscreen:
            self.windowed_size = (self.width, self.height)
            self.fullscreen = True
            pygame.display.set_mode((0, 0), pygame.FULLSCREEN)
        else:
            self.fullscreen = False
            pygame.display.set_mode(self.windowed_size, pygame.RESIZABLE)
        self.sync()
        return old


# ---------------------------------------------------------------------------
# Backdrop: day/night sky, parallax skyline, drifting clouds, twinkling stars
# ---------------------------------------------------------------------------
def make_cloud(rng, color):
    """A chunky pixel-art cloud (drawn at half resolution, then doubled)."""
    width = rng.randint(24, 44)
    height = rng.randint(11, 15)
    shade = lerp_color(color, (120, 170, 170), 0.18)
    surf = pygame.Surface((width, height), pygame.SRCALPHA)
    base_h = height // 2
    pygame.draw.rect(surf, color, (3, height - base_h, width - 6, base_h), border_radius=base_h // 2)
    for _ in range(rng.randint(2, 3)):
        r = rng.randint(base_h - 1, base_h + 3)
        cx = rng.randint(r, width - r - 1)
        pygame.draw.circle(surf, color, (cx, height - base_h), r)
    for y in range(height - 2, height):
        for x in range(width):
            if surf.get_at((x, y))[3] > 0:
                surf.set_at((x, y), shade)
    surf = pygame.transform.scale(surf, (width * 2, height * 2))
    surf.set_alpha(215)
    return surf


class Backdrop:
    def __init__(self, assets):
        self.assets = assets
        self.w = self.h = 0
        self.clouds = []
        self.stars = []
        self.night_buf = None

    def resize(self, w, h):
        self.w, self.h = w, h
        self.night_buf = pygame.Surface((w, h)).convert()
        rng = random.Random(7)
        tile_h = self.assets.bg['day'].get_height()
        top = h - tile_h
        sky_bottom = top + 290                       # above the skyline
        self.clouds = []
        count = max(4, int(w * max(sky_bottom, 1) / 60000))
        variants = [make_cloud(rng, self.assets.cloud_color) for _ in range(4)]
        for _ in range(count):
            near = rng.random()
            self.clouds.append({'x': rng.uniform(-60, w), 'y': rng.uniform(16, max(40, sky_bottom - 50)),
                                'k': 0.03 + 0.05 * near, 'img': rng.choice(variants)})
        self.stars = []
        star_area = max(0, top + 130)
        for _ in range(int(w * star_area / 9000)):
            self.stars.append((rng.randrange(0, w, 2), rng.randrange(0, max(2, star_area), 2),
                               rng.uniform(0, 6.28), rng.random() < 0.18))

    def advance(self, dx):
        for c in self.clouds:
            c['x'] -= dx * c['k']
            width = c['img'].get_width()
            if c['x'] + width < 0:
                c['x'] += self.w + width + random.randint(0, 80)

    def draw(self, surface, night_mix, bg_off, t):
        if night_mix < 0.999:
            self._layer(surface, 'day', bg_off, t)
        if night_mix > 0.001:
            if night_mix >= 0.999:
                self._layer(surface, 'night', bg_off, t)
            else:
                self._layer(self.night_buf, 'night', bg_off, t)
                self.night_buf.set_alpha(int(night_mix * 255))
                surface.blit(self.night_buf, (0, 0))

    def _layer(self, surface, kind, bg_off, t):
        tile = self.assets.bg[kind]
        tile_w, tile_h = tile.get_size()
        top = self.h - tile_h
        if top > 0:
            surface.fill(self.assets.sky[kind], (0, 0, self.w, top))
        x = -(bg_off % tile_w)
        while x < self.w:
            surface.blit(tile, (x, top))
            x += tile_w
        if kind == 'day':
            for c in self.clouds:
                surface.blit(c['img'], (int(c['x']), int(c['y'])))
        else:
            sky = self.assets.sky['night']
            for x, y, phase, big in self.stars:
                glow = 0.5 + 0.5 * math.sin(t * 2.2 + phase)
                color = lerp_color(sky, (174, 232, 210), 0.25 + 0.75 * glow)
                surface.fill(color, (x, y, 2, 2))
                if big and glow > 0.6:
                    surface.fill(color, (x - 2, y, 6, 2))
                    surface.fill(color, (x, y - 2, 2, 6))


# ---------------------------------------------------------------------------
# Game objects
# ---------------------------------------------------------------------------
_ROTATED = {}


class Bird:
    FRAME_ORDER = (0, 1, 2, 1)

    def __init__(self, skin, x, y):
        self.skin = skin
        self.x, self.y = float(x), float(y)
        self.vy = 0.0
        self.angle = 0.0
        self.anim_t = 0.0
        self.dead = False

    @property
    def frame(self):
        if self.dead:
            return 1
        return self.FRAME_ORDER[int(self.anim_t * BIRD_ANIM_FPS) % 4]

    @property
    def rect(self):
        return pygame.Rect(int(self.x), int(self.y), self.skin.width, self.skin.height)

    @property
    def mask(self):
        return self.skin.masks[self.frame]

    @property
    def opaque_top(self):
        return self.skin.tops[self.frame]

    @property
    def opaque_bottom(self):
        return self.skin.bottoms[self.frame]

    @property
    def center(self):
        return self.x + self.skin.width / 2, self.y + self.skin.height / 2

    def flap(self):
        self.vy = -FLAP_SPEED

    def animate(self, dt):
        self.anim_t += dt

    def step(self, dt):
        """Advance the physics. Returns True if the bird just bumped the sky."""
        self.vy = min(self.vy + GRAVITY * dt, TERMINAL_SPEED)
        self.y += self.vy * dt
        bumped = False
        if self.y < 0:                       # the sky is not an escape route
            self.y = 0
            if self.vy < 0:
                self.vy = 0
                bumped = True
        return bumped

    def update_angle(self, dt):
        if self.dead:
            target, rate = -90.0, 16.0
        else:
            target, rate = clamp(-self.vy * 0.065, -75.0, 28.0), 12.0
        self.angle += (target - self.angle) * min(1.0, dt * rate)

    def image(self):
        quantised = int(round(self.angle / 4.0)) * 4
        key = (self.skin.name, self.frame, quantised)
        image = _ROTATED.get(key)
        if image is None:
            base = self.skin.frames[self.frame]
            image = base if quantised == 0 else pygame.transform.rotate(base, quantised)
            _ROTATED[key] = image
        return image

    def draw(self, surface):
        image = self.image()
        surface.blit(image, image.get_rect(center=(round(self.center[0]), round(self.center[1]))))


class PipePair:
    """A top and a bottom pipe sharing one gap (which may bob up and down)."""

    def __init__(self, x, gap_top, gap, color, amplitude=0.0, period=2.4):
        self.x = x
        self.base_top = gap_top
        self.gap = gap
        self.color = color
        self.amplitude = amplitude
        self.period = period
        self.phase = random.uniform(0, math.tau) if amplitude else 0.0
        self.scored = False
        self.paid = False             # combo points already awarded for this obstacle
        self.min_margin = 10 ** 6     # tightest clearance seen while the bird passed
        self.clean = True             # False if the bird ever overlapped the pipe
        self.checked = False          # close call already judged
        self.saved = False            # a tap was needed at the last moment inside this pipe

    @property
    def gap_top(self):
        return int(round(self.base_top + self.amplitude * math.sin(self.phase)))

    def advance(self, dx, dt):
        self.x -= dx
        if self.amplitude:
            self.phase += dt * math.tau / self.period

    def draw(self, surface, art):
        pipes = art.sets[self.color]
        x, top = int(round(self.x)), self.gap_top
        surface.blit(pipes.top, (x, top - art.height))
        surface.blit(pipes.bottom, (x, top + self.gap))

    def collides(self, bird, art):
        pipes = art.sets[self.color]
        bx, by = bird.rect.topleft
        x, top = int(round(self.x)), self.gap_top
        mask = bird.mask
        return bool(mask.overlap(pipes.top_mask, (x - bx, top - art.height - by))
                    or mask.overlap(pipes.bottom_mask, (x - bx, top + self.gap - by)))


class Particle:
    __slots__ = ('x', 'y', 'vx', 'vy', 'life', 'max_life', 'color', 'size',
                 'gravity', 'drag', 'angle', 'spin', 'feather')

    def __init__(self, x, y, vx, vy, life, color, size, gravity=0.0, drag=0.0,
                 spin=0.0, feather=False):
        self.x, self.y, self.vx, self.vy = x, y, vx, vy
        self.life = self.max_life = life
        self.color, self.size = color, size
        self.gravity, self.drag = gravity, drag
        self.angle = random.uniform(0, math.tau)
        self.spin = spin
        self.feather = feather


class Particles:
    def __init__(self):
        self.items = []

    def clear(self):
        self.items.clear()

    def add(self, *args, **kwargs):
        self.items.append(Particle(*args, **kwargs))

    def shift(self, dy):
        for p in self.items:
            p.y += dy

    def update(self, dt, floor_y=None):
        alive = []
        for p in self.items:
            p.life -= dt
            if p.life <= 0:
                continue
            p.vy += p.gravity * dt
            damping = max(0.0, 1 - p.drag * dt)
            p.vx *= damping
            p.vy *= damping if p.drag else 1
            p.x += p.vx * dt
            p.y += p.vy * dt
            p.angle += p.spin * dt
            if floor_y is not None and p.gravity and p.y > floor_y:
                p.y = floor_y                       # settle on the ground
                p.vx *= 0.4
                p.vy = 0.0
                p.spin = 0.0
            alive.append(p)
        self.items = alive

    def draw(self, surface):
        for p in self.items:
            frac = p.life / p.max_life
            if p.feather:
                half = max(2.0, p.size * (0.35 + 0.65 * frac)) / 2
                dx, dy = math.cos(p.angle) * half, math.sin(p.angle) * half
                pygame.draw.line(surface, p.color, (p.x - dx, p.y - dy), (p.x + dx, p.y + dy), 2)
            else:
                size = max(2, (int(p.size * (0.4 + 0.6 * frac)) // 2) * 2)
                surface.fill(p.color, (int(p.x) - size // 2, int(p.y) - size // 2, size, size))


# ---------------------------------------------------------------------------
# Procedural pixel art for the score panel, medals and icons
# ---------------------------------------------------------------------------
PANEL_W, PANEL_H = 226, 118

MEDAL_PALETTES = {
    'bronze': {'base': (205, 127, 50), 'light': (244, 178, 104), 'dark': (138, 80, 30)},
    'silver': {'base': (186, 192, 204), 'light': (240, 243, 250), 'dark': (116, 122, 140)},
    'gold': {'base': (240, 190, 40), 'light': (255, 238, 130), 'dark': (170, 118, 18)},
    'platinum': {'base': (150, 222, 238), 'light': (246, 254, 255), 'dark': (84, 148, 176)},
}
STAR_BITMAP = ('...#...', '..###..', '#######', '.#####.', '..###..', '.##.##.', '.#...#.')


def make_medal(kind):
    pal = MEDAL_PALETTES[kind]
    s = pygame.Surface((21, 21), pygame.SRCALPHA)
    c = (10, 10)
    pygame.draw.circle(s, DARK, c, 10)
    pygame.draw.circle(s, pal['dark'], c, 9)
    pygame.draw.circle(s, pal['base'], c, 8)
    pygame.draw.circle(s, pal['dark'], c, 6)
    pygame.draw.circle(s, pal['base'], c, 5)
    for deg in range(205, 262, 6):                      # shine along the upper-left rim
        a = math.radians(deg)
        s.set_at((round(10 + 7.2 * math.cos(a)), round(10 - 7.2 * math.sin(a))), pal['light'])
    for dy, row in enumerate(STAR_BITMAP):
        for dx, cell in enumerate(row):
            if cell == '#':
                s.set_at((7 + dx, 7 + dy + 1), pal['dark'])
    for dy, row in enumerate(STAR_BITMAP):
        for dx, cell in enumerate(row):
            if cell == '#':
                s.set_at((7 + dx, 7 + dy), pal['light'])
    return pygame.transform.scale(s, (42, 42))


def make_panel():
    w, h = PANEL_W // 2, PANEL_H // 2
    s = pygame.Surface((w, h), pygame.SRCALPHA)
    pygame.draw.rect(s, DARK, (0, 0, w, h), border_radius=4)
    pygame.draw.rect(s, (198, 189, 120), (2, 2, w - 4, h - 4), border_radius=3)
    pygame.draw.rect(s, SAND, (2, 2, w - 4, h - 5), border_radius=3)
    pygame.draw.rect(s, DARK, (10, 19, 24, 24), border_radius=2)
    pygame.draw.rect(s, (196, 186, 118), (11, 20, 22, 22), border_radius=2)
    return pygame.transform.scale(s, (PANEL_W, PANEL_H))


def medal_for(score):
    for threshold, kind in MEDALS:
        if score >= threshold:
            return kind
    return None


# ---------------------------------------------------------------------------
# Achievements
#
# HOW TO ADD ONE: append a row to one of the groups below (or a new group).
# Nothing else needs to change. A row is
#     (key, name, hint, desc, tier, event, test)
#     key     unique id stored in the save file (never rename an existing one)
#     name    shown once unlocked
#     hint    cryptic one-liner shown while locked
#     desc    plain one-liner shown once unlocked
#     tier    medal look: 'bronze' | 'silver' | 'gold' | 'platinum'
#     event   which game event to listen to (see EVENTS below)
#     test    test(game, **event_data) -> True to unlock (None = always)
# A brand-new kind of trigger needs one line in the game: self.emit('name', ...)
# Retroactive credit for old save files: RETRO maps a key to retro(save).
#
# EVENTS (data passed to test):
#   launch      game opened ........ gap (s since last open), sessions, prev_gap, prev_runs
#   run_start   a run began ........ hour, waited, periods, session_runs, dark, mirror
#   score       a pipe was passed .. score, moving_passed, pipes_total
#   death       the bird crashed ... score, reason, flaps, scores (this session)
#   restart     restart after a loss  streak, total, quick
#   night       the sky turned to night
#   ceiling     bumped the sky ..... bumps
#   close_call  cleared a pipe within CLOSE_CALL_PX .. margin
#   close_streak, last_second, airtime, flap, paused
#   skin        bird picked ........ seen, total
#   fps, window, window_leave, shortcut, dev_note, konami
#   menu_click  hidden hotspot ..... zone, taps
#   menu_seq, menu_wait (idle, menu_time), ground_click (total), play_time (secs)
#   phenomenon  hidden event ....... kind, seen (set of kinds ever seen)
#   secret_open / secret_page ...... page
#   code_ok / code_wrong ........... code, n
#   skin_unlock ..... which
#   history     opened the session history
#   combo       combo=n, multiplier=m        after every pipe pass (combo system)
#   perfect     count=n                      a PERFECT pass; n = how many this run
#   unlock      any achievement was just unlocked (for meta achievements)
# ---------------------------------------------------------------------------
SECRET_HINT = 'A true secret. No hints here.'

GROUPS = (
    ('CLASSIC', 'CLASSIC FLIGHT'),
    ('COMBO', 'COMBO MASTERY'),
    ('I', 'I. HIDDEN DISCOVERIES'),
    ('II', 'II. STRANGE BEHAVIORS'),
    ('III', 'III. UNUSUAL FLIGHT'),
    ('IV', 'IV. STRANGE NUMBERS'),
    ('V', 'V. HIDDEN INTERACTIONS'),
    ('VI', 'VI. STRANGE EVENTS'),
    ('VII', 'VII. PERSISTENCE AND OBSESSION'),
    ('VIII', 'VIII. THE DARK COLLECTION'),
    ('IX', 'IX. ULTRA RARE SECRETS'),
    ('X', 'X. THE FINAL MYSTERIES'),
)
ORDINARY_GROUPS = ('CLASSIC', 'COMBO', 'I', 'II', 'III', 'IV', 'V', 'VI', 'VII')   # for "The Completionist"
DAY = 86400


class Achievement:
    def __init__(self, key, name, hint, desc, tier='bronze', event=None,
                 test=None, retro=None, secret=False, group='CLASSIC'):
        self.key, self.name, self.desc, self.tier = key, name, desc, tier
        self.hint = SECRET_HINT if secret else hint
        self.event, self.test, self.retro, self.secret = event, test, retro, secret
        self.group = group


def _make(group, rows):
    return [Achievement(k, n, h, d, t, e, f, group=group) for k, n, h, d, t, e, f in rows]


# Small test builders (keep the tables below readable)
def _score(n):
    return lambda g, score, **_: score == n


def _ge(field, n):
    return lambda g, **data: data[field] >= n


def _kind(name):
    return lambda g, kind, **_: kind == name


def _zone(*names):
    return lambda g, zone, **_: zone in names


def _code(word):
    return lambda g, code, **_: code == word


def _page(name):
    return lambda g, page, **_: page == name


def _total(n):
    return lambda g, **_: g.achievements.count >= n


def _evenly(g, **_):
    """10 taps whose gaps differ by at most 0.05 s."""
    t = g.flap_times
    if len(t) < 10:
        return False
    gaps = [b - a for a, b in zip(t, t[1:])]
    return max(gaps) - min(gaps) <= 0.05 and 0.2 <= sum(gaps) / len(gaps) <= 1.0


def _erratic(g, **_):
    """Eight gaps in a row that keep changing by 40 % or more."""
    t = g.flap_times
    if len(t) < 10:
        return False
    gaps = [b - a for a, b in zip(t, t[1:])]
    changes = sum(1 for a, b in zip(gaps, gaps[1:]) if max(a, b) > 1.4 * max(1e-3, min(a, b)))
    return changes >= 7


ARCHITECT_KEYS = ('curious_mind', 'knock_knock', 'forgotten_button', 'hidden_door', 'double_tap',
                  'triple_knock', 'the_sequence', 'the_code', 'hidden_key', 'the_invisible')
GLITCH_KINDS = ('glitch', 'distort', 'static', 'strange', 'mystery')
OBJECT_KINDS = ('ufo', 'watcher', 'orb', 'curtain', 'warnsign', 'disappear')

ACHIEVEMENTS = (
    # -- the original ones (the four that overlap the new list live in III/IV) --
    _make('CLASSIC', [
        ('first_flight', 'First Flight', 'Every journey begins with one pipe', 'Pass your first pipe.',
         'bronze', 'score', lambda g, score, **_: score >= 1),
        ('double_digits', 'Double Digits', 'Two numbers are better than one', 'Score 10 in a single run.',
         'bronze', 'score', lambda g, score, **_: score >= 10),
        ('night_owl', 'Night Owl', 'The sky changes its mind', 'Watch the sky turn to night.',
         'silver', 'night', None),
        ('hold_breath', 'Hold Your Breath', 'It gets faster and tighter up ahead',
         'Score 40, where the game hits top speed.', 'platinum', 'score', lambda g, score, **_: score >= 40),
        ('bobbing', 'Bobbing For Pipes', 'Some pipes cannot sit still', 'Pass 5 moving pipes in one run.',
         'silver', 'score', _ge('moving_passed', 5)),
        ('ceiling', 'Ceiling Hugger', 'The sky has a lid. Test it.', 'Bonk the top of the sky 10 times in one run.',
         'bronze', 'ceiling', _ge('bumps', 10)),
        ('fashionista', 'Fashionista', 'A new look for every mood', 'Try all three birds.',
         'silver', 'skin', lambda g, seen, total, **_: seen >= total),
        ('pipe_dream', 'Pipe Dream', 'Keep going. And going. And going', 'Pass 500 pipes in total.',
         'gold', 'score', _ge('pipes_total', 500)),
        ('black_box', 'Black Box', 'Every flight leaves a trace', 'Open the session history.',
         'bronze', 'history', None),
    ]) + [
        Achievement('pixel_peeper', 'Pixel Peeper', None, 'Turn on the FPS counter with F3.',
                    tier='bronze', event='fps', secret=True),
        Achievement('window_shopper', 'Window Shopper', None, 'Go fullscreen or resize the window mid-run.',
                    tier='bronze', event='window', secret=True),
    ]
    + _make('COMBO', [
        ('combo_starter', 'Combo Starter', 'Keep the streak alive', 'Reach a combo of 5.',
         'bronze', 'combo', _ge('combo', 5)),
        ('perfect_rhythm', 'Perfect Rhythm', 'Find your rhythm', 'Reach a combo of 10.',
         'silver', 'combo', _ge('combo', 10)),
        ('combo_master', 'Combo Master', 'The streak grows hotter', 'Reach a combo of 20.',
         'gold', 'combo', _ge('combo', 20)),
        ('unstoppable', 'Unstoppable', 'Nothing can stop you now', 'Reach a combo of 30.',
         'platinum', 'combo', _ge('combo', 30)),
        ('precision_pilot', 'Precision Pilot', 'Aim for the middle of the gap',
         'Make 10 PERFECT passes in one run.', 'gold', 'perfect', _ge('count', 10)),
    ])
    + _make('I', [
        ('the_beginning', 'The Beginning', 'Every journey has a secret.', 'Start the game for the first time.',
         'bronze', 'launch', None),
        ('curious_mind', 'Curious Mind', 'Something is hiding in plain sight.', 'Click the menu bird 5 times.',
         'bronze', 'menu_click', lambda g, zone, **_: zone == 'bird' and g.logo_clicks >= 5),
        ('knock_knock', 'Knock Knock', 'Is anyone there?', 'Click the game title 10 times.',
         'bronze', 'menu_click', lambda g, zone, **_: zone == 'title' and g.title_clicks >= 10),
        ('forgotten_button', 'The Forgotten Button', 'Not everything is decorative.',
         'Click an unused corner of the menu.', 'bronze', 'menu_click', _zone('corner_bl', 'corner_br')),
        ('secret_listener', 'Secret Listener', 'Silence has a voice.', 'Wait on the menu for 60 seconds untouched.',
         'bronze', 'menu_wait', _ge('idle', 60)),
        ('the_observer', 'The Observer', 'Someone might be watching.', 'Stay on the menu for 5 minutes.',
         'silver', 'menu_wait', _ge('menu_time', 300)),
        ('wrong_place', 'Wrong Place', 'You are looking in the wrong place.', 'Click the ground 20 times.',
         'bronze', 'ground_click', _ge('total', 20)),
        ('hidden_door', 'Hidden Door', 'Every wall has a weakness.', 'Discover a secret menu interaction.',
         'bronze', 'menu_click', None),
        ('other_side', 'The Other Side', 'There is more than one world.', 'Open a hidden screen.',
         'silver', 'secret_open', None),
        ('uninvited_guest', 'Uninvited Guest', 'You were not supposed to find this.', 'Trigger a hidden event.',
         'silver', 'phenomenon', None),
    ])
    + _make('II', [
        ('patient_one', 'The Patient One', 'Time reveals everything.', 'Wait 2 minutes before starting a run.',
         'silver', 'run_start', _ge('waited', 120)),
        ('sleepless', 'Sleepless', 'The night remembers.', 'Play at midnight.',
         'silver', 'run_start', lambda g, hour, **_: hour == 0),
        ('early_bird', 'Early Bird', 'The world is still asleep.', 'Play at 5 AM.',
         'silver', 'run_start', lambda g, hour, **_: hour == 5),
        ('time_traveler', 'Time Traveler', 'Time is not what it seems.', 'Play in three different time periods.',
         'silver', 'run_start', _ge('periods', 3)),
        ('the_return', 'The Return', 'You came back.', 'Reopen the game after 24 hours.',
         'silver', 'launch', _ge('gap', DAY)),
        ('the_forgotten', 'The Forgotten', 'Did you miss something?', 'Return after 7 days.',
         'gold', 'launch', _ge('gap', 7 * DAY)),
        ('deja_vu', 'Deja Vu', "Haven't we done this before?", 'Restart 5 times in a row.',
         'bronze', 'restart', _ge('streak', 5)),
        ('endless_loop', 'Endless Loop', 'Again. And again. And again.', 'Restart 20 times without leaving.',
         'silver', 'restart', _ge('total', 20)),
        ('the_hesitation', 'The Hesitation', 'Why are you waiting?', 'Sit on the menu for 10 minutes.',
         'gold', 'menu_wait', _ge('menu_time', 600)),
        ('one_more_time', 'One More Time', 'You know what comes next.', 'Restart right after losing, 10 times.',
         'silver', 'restart', _ge('quick', 10)),
    ])
    + _make('III', [
        ('hairs_breadth', 'Ghost Flight', 'You almost disappeared.', 'Slip past a pipe with 2 pixels to spare.',
         'gold', 'close_call', None),
        ('barely_alive', 'Barely Alive', "That wasn't luck.", 'Brush a pipe edge with 0 pixels to spare.',
         'platinum', 'close_call', lambda g, margin, **_: margin == 0),
        ('no_wings', 'No Wings Needed', 'Gravity can be strange.', 'Stay airborne 0.8 seconds without tapping.',
         'silver', 'airtime', None),
        ('silent', 'Silent Flight', 'Silence is powerful.', 'Score 5 with the sound off the whole run.',
         'silver', 'score', lambda g, score, **_: g.muted_run and score >= 5),
        ('the_stillness', 'The Stillness', "Don't move.", 'Keep a run paused for 10 seconds.',
         'silver', 'paused', _ge('secs', 10)),
        ('the_rhythm', 'The Rhythm', 'Follow the pattern.', 'Tap 10 times at perfectly even intervals.',
         'gold', 'flap', _evenly),
        ('the_unpredictable', 'The Unpredictable', 'Chaos has its own rules.',
         'Keep changing your tapping rhythm.', 'silver', 'flap', _erratic),
        ('last_second', 'Last Second', 'One second changes everything.', 'Tap at the last moment inside a pipe.',
         'gold', 'last_second', None),
        ('the_survivor', 'The Survivor', 'Something protects you.', 'Survive 10 close calls in a row.',
         'gold', 'close_streak', _ge('n', 10)),
        ('untouched', 'Untouched', 'Less is more.', 'Score 20 with very few taps.',
         'gold', 'death', lambda g, score, flaps, **_: score >= 20 and flaps <= 2.2 * score),
    ])
    + _make('IV', [
        ('unlucky_13', 'Thirteen', 'An unlucky number?', 'Finish a run at exactly 13 points.',
         'silver', 'death', _score(13)),
        ('the_double', 'The Double', 'Two are better than one.', 'Finish a run at exactly 22 points.',
         'silver', 'death', _score(22)),
        ('triple_trouble', 'Triple Trouble', 'Three knocks on the door.', 'Finish a run at exactly 33 points.',
         'silver', 'death', _score(33)),
        ('the_answer', 'The Answer', 'You already know the question.', 'Finish a run at exactly 42 points.',
         'gold', 'death', _score(42)),
        ('devils_number', "The Devil's Number", "Don't look behind you.", 'Finish a run at exactly 666 points.',
         'platinum', 'death', _score(666)),
        ('perfect_circle', 'The Perfect Circle', 'A complete beginning.', 'Finish a run at exactly 100 points.',
         'platinum', 'death', _score(100)),
        ('repetition', 'Repetition', 'Coincidence is suspicious.', 'Finish three runs with identical scores.',
         'silver', 'death', lambda g, score, scores, **_: score >= 1 and scores[-3:] == [score] * 3),
        ('mirror_numbers', 'Mirror Numbers', 'Look closer.', 'Finish a run at exactly 121 points.',
         'platinum', 'death', _score(121)),
        ('the_countdown', 'The Countdown', 'Something is approaching.', 'Finish on exactly 10, then 9, then 8.',
         'gold', 'death', lambda g, scores, **_: scores[-3:] == [10, 9, 8]),
        ('rock_bottom', 'Zero', 'Everything begins at nothing.', 'Crash without scoring a single point.',
         'bronze', 'death', _score(0)),
    ])
    + _make('V', [
        ('dont_touch', "Don't Touch", 'It may come to you.', 'Leave the menu untouched for 3 minutes.',
         'silver', 'menu_wait', _ge('idle', 180)),
        ('double_tap', 'Double Tap', 'Two taps. One secret.', 'Double-click a hidden menu element.',
         'bronze', 'menu_click', _ge('taps', 2)),
        ('triple_knock', 'Triple Knock', 'Three knocks are enough.', 'Click one hidden spot 3 times quickly.',
         'silver', 'menu_click', _ge('taps', 3)),
        ('the_sequence', 'The Sequence', 'Remember the order.', 'Click the corners in a secret order.',
         'gold', 'menu_seq', None),
        ('the_code', 'The Code', 'Some doors need a password.', 'Find the hidden key combination.',
         'gold', 'konami', None),
        ('wrong_password', 'Wrong Password', 'Access denied.', 'Enter a wrong secret code 5 times.',
         'bronze', 'code_wrong', _ge('n', 5)),
        ('right_password', 'The Right Password', 'You were expected.', 'Enter the correct secret code.',
         'silver', 'code_ok', _code('HAPPY')),
        ('hidden_key', 'The Hidden Key', 'The key was always there.', 'Discover a secret keyboard shortcut.',
         'silver', 'shortcut', None),
        ('the_invisible', 'The Invisible', "Can you see what isn't there?", 'Click a completely transparent element.',
         'silver', 'menu_click', _zone('door')),
        ('dev_secret', "Developer's Secret", 'A message from the creator.', 'Find the developer easter egg.',
         'gold', 'dev_note', None),
    ])
    + _make('VI', [
        ('the_glitch', 'The Glitch', 'Something went wrong.', 'Trigger a hidden visual glitch event.',
         'silver', 'phenomenon', _kind('glitch')),
        ('not_a_bug', 'Not a Bug', "It's not a mistake.", 'Discover a deliberately strange behavior.',
         'silver', 'phenomenon', _kind('strange')),
        ('distorted_reality', 'Distorted Reality', 'Reality is unstable.', 'Trigger a special screen effect.',
         'silver', 'phenomenon', _kind('distort')),
        ('the_disappearance', 'The Disappearance', 'It was here a moment ago.', 'Witness a hidden object disappear.',
         'silver', 'phenomenon', _kind('disappear')),
        ('the_visitor', 'The Visitor', 'Someone has arrived.', 'Encounter a rare hidden character.',
         'gold', 'phenomenon', _kind('visitor')),
        ('the_phantom', 'The Phantom', "It isn't your reflection.", 'Encounter a mysterious bird variant.',
         'gold', 'phenomenon', _kind('phantom')),
        ('the_unknown', 'The Unknown', 'You cannot explain it.', 'Trigger a random secret event.',
         'silver', 'phenomenon', _kind('mystery')),
        ('out_of_place', 'Out of Place', "That doesn't belong here.", 'Spot an unusual object in the background.',
         'silver', 'phenomenon', _kind('ufo')),
        ('the_warning', 'The Warning', 'You have been warned.', 'Trigger a hidden warning message.',
         'silver', 'phenomenon', _kind('warning')),
        ('the_signal', 'The Signal', 'Someone is trying to communicate.', 'Discover a secret visual signal.',
         'silver', 'phenomenon', _kind('signal')),
    ])
    + _make('VII', [
        ('still_here', 'Still Here?', "You haven't left yet?", 'Play 20 runs in one session.',
         'silver', 'run_start', _ge('session_runs', 20)),
        ('familiar_face', 'Familiar Face', 'We meet again.', 'Open the game 10 different times.',
         'silver', 'launch', _ge('sessions', 10)),
        ('the_collector', 'The Collector', 'You are collecting secrets.', 'Unlock 25 achievements.',
         'silver', 'unlock', _total(25)),
        ('halfway_there', 'Halfway There', 'Half the truth remains.', 'Unlock 50 achievements.',
         'gold', 'unlock', _total(50)),
        ('almost_everything', 'Almost Everything', 'Something is still missing.', 'Unlock 75 achievements.',
         'gold', 'unlock', _total(75)),
        ('completionist', 'The Completionist', 'But are they all ordinary?', 'Unlock every ordinary achievement.',
         'platinum', 'unlock',
         lambda g, **_: g.achievements.complete(ORDINARY_GROUPS, exclude=('completionist',))),
        ('the_obsession', 'The Obsession', 'Time flies differently here.', 'Play for 60 minutes in total.',
         'gold', 'play_time', _ge('secs', 3600)),
        ('the_ritual', 'The Ritual', 'Rituals must be repeated.', 'Get the same first-run score in 5 sessions.',
         'gold', 'ritual', lambda g, scores, **_: len(scores) >= 5 and scores[-5:] == [scores[-1]] * 5 and scores[-1] >= 1),
        ('last_attempt', 'The Last Attempt', 'One final chance.', 'Play exactly one run after a week away.',
         'gold', 'launch', lambda g, prev_gap, prev_runs, **_: prev_runs == 1 and prev_gap >= 7 * DAY),
        ('never_give_up', 'Never Give Up', 'Failure remembers you.', 'Lose 100 times.',
         'silver', 'death', lambda g, **_: g.save['stats'].get('losses', 0) >= 100),
    ])
    + _make('VIII', [
        ('blackout', 'Blackout', 'Darkness reveals things.', 'Score in the hidden dark mode.',
         'silver', 'score', lambda g, **_: g.dark_mode),
        ('the_dark_bird', 'The Dark Bird', 'Some wings are darker.', 'Discover the hidden black bird skin.',
         'gold', 'skin_unlock', lambda g, which, **_: which == 'black'),
        ('lost_signal', 'Lost Signal', 'Connection lost.', 'Trigger a special communication interruption.',
         'silver', 'phenomenon', _kind('static')),
        ('the_warning_sign', 'The Warning Sign', "Don't ignore the sign.", 'Discover a hidden warning symbol.',
         'silver', 'phenomenon', _kind('warnsign')),
        ('forgotten_memory', 'Forgotten Memory', 'Someone left a message.', 'Find a hidden message in the credits.',
         'gold', 'secret_page', _page('credits')),
        ('the_empty_room', 'The Empty Room', 'Why is this here?', 'Open a hidden empty screen.',
         'silver', 'secret_page', _page('empty')),
        ('behind_curtain', 'Behind the Curtain', 'Look beyond the scenery.', 'Discover a secret background element.',
         'silver', 'phenomenon', _kind('curtain')),
        ('the_watcher', 'The Watcher', 'It has been watching.', 'Trigger a rare background animation.',
         'gold', 'phenomenon', _kind('watcher')),
        ('the_last_light', 'The Last Light', 'One light remains.', 'Discover a hidden light source.',
         'silver', 'phenomenon', _kind('orb')),
        ('the_unseen', 'The Unseen', 'There is more than meets the eye.', 'Discover 5 hidden objects.',
         'gold', 'phenomenon', lambda g, seen, **_: len(seen.intersection(OBJECT_KINDS)) >= 5),
    ])
    + _make('IX', [
        ('one_in_a_million', '1 in a Million', 'Luck has a strange face.', 'Trigger an extremely rare random event.',
         'platinum', 'phenomenon', _kind('jackpot')),
        ('the_impossible', 'The Impossible', 'Impossible is temporary.', 'Score 25 in the hidden dark mode.',
         'platinum', 'score', lambda g, score, **_: g.dark_mode and score >= 25),
        ('forgotten_code', 'The Forgotten Code', 'Some codes should stay buried.',
         'Discover an obscure secret combination.', 'gold', 'code_ok', _code('XYZZY')),
        ('secret_room', 'The Secret Room', 'You were never meant to enter.', 'Unlock a hidden room.',
         'gold', 'secret_page', _page('room')),
        ('alternate_ending', 'The Alternate Ending', "This wasn't the real ending.", 'Discover a hidden ending.',
         'gold', 'secret_page', _page('ending')),
        ('the_other_bird', 'The Other Bird', 'Who is flying now?', 'Unlock a completely different character.',
         'gold', 'skin_unlock', lambda g, which, **_: which == 'ghost'),
        ('parallel_world', 'The Parallel World', 'Another world exists.', 'Play a run in the secret mirror world.',
         'gold', 'score', lambda g, **_: g.mirror),
        ('glitch_hunter', 'The Glitch Hunter', 'You found the cracks.', 'Discover 5 different hidden glitches.',
         'gold', 'phenomenon', lambda g, seen, **_: len(seen.intersection(GLITCH_KINDS)) >= 5),
        ('the_architect', 'The Architect', 'You know how it works.', 'Discover every hidden menu interaction.',
         'platinum', 'unlock', lambda g, **_: g.achievements.has_all(ARCHITECT_KEYS)),
        ('the_forbidden', 'The Forbidden', 'You crossed the line.', 'Unlock a particularly obscure secret.',
         'gold', 'code_ok', _code('FORBIDDEN')),
    ])
    + _make('X', [
        ('who_am_i', 'Who Am I?', 'Have we met before?', 'Discover a hidden identity message.',
         'gold', 'code_ok', _code('WHOAMI')),
        ('beginning_again', 'The Beginning Again', 'Everything repeats.', 'Complete a secret sequence that restarts it.',
         'gold', 'code_ok', _code('AGAIN')),
        ('beyond_screen', 'Beyond the Screen', "The screen isn't the limit.", 'Drag the mouse out of the window.',
         'silver', 'window_leave', None),
        ('the_creator', 'The Creator', 'Every world has an author.', "Find the creator's hidden message.",
         'gold', 'code_ok', _code('AUTHOR')),
        ('ninety_ninth', 'The 99th Secret', 'One remains.', 'Unlock 99 achievements.',
         'platinum', 'unlock', _total(99)),
        ('final_door', 'The Final Door', 'You know what to do.', 'Discover the final hidden interaction.',
         'gold', 'code_ok', _code('OPEN')),
        ('no_turning_back', 'No Turning Back', 'There is no return.', 'Unlock a secret achievement chain.',
         'platinum', 'unlock',
         lambda g, **_: g.achievements.in_order('right_password', 'forgotten_code', 'the_forbidden', 'beginning_again')),
        ('the_truth', 'The Truth', 'Now you understand.', "Discover the game's deepest secret.",
         'gold', 'code_ok', _code('TRUTH')),
        ('last_secret', 'The Last Secret', 'This was always waiting.', 'Unlock every other achievement.',
         'platinum', 'unlock',
         lambda g, **_: g.achievements.complete(None, exclude=('last_secret', 'end_is_a_lie'))),
        ('end_is_a_lie', 'THE END IS A LIE', 'Look again.', 'Discover the ultimate hidden ending.',
         'platinum', 'code_ok', _code('LIE')),
    ])
)
assert len({a.key for a in ACHIEVEMENTS}) == len(ACHIEVEMENTS), 'duplicate achievement key'
ACH_BY_GROUP = {code: [a for a in ACHIEVEMENTS if a.group == code] for code, _ in GROUPS}
ACH_BY_KEY = {a.key: a for a in ACHIEVEMENTS}

# Retroactive credit: what an old save file already proves (granted silently).
RETRO = {
    'first_flight': lambda save: save['best'] >= 1,
    'double_digits': lambda save: save['best'] >= 10,
    'night_owl': lambda save: save['best'] >= 50,
    'hold_breath': lambda save: save['best'] >= 40,
}
for _a in ACHIEVEMENTS:
    _a.retro = RETRO.get(_a.key)


class Achievements:
    """Tracks what is unlocked (persisted in the save file) and what to announce."""

    def __init__(self, save, catalog):
        self.save = save
        self.catalog = catalog
        self.game = None                     # set by the Game; needed for 'unlock' events
        self.queue = []                      # unlocked, waiting for their banner
        self.done = {k for k in save['unlocked'] if isinstance(k, str)}
        self.by_event = {}
        for a in catalog:
            if a.event:
                self.by_event.setdefault(a.event, []).append(a)

    def is_unlocked(self, achievement):
        return achievement.key in self.done

    def has(self, key):
        return key in self.done

    def has_all(self, keys):
        return all(k in self.done for k in keys)

    def complete(self, groups, exclude=()):
        """True if every achievement (of the given groups, or of all) is unlocked."""
        return all(a.key in self.done for a in self.catalog
                   if a.key not in exclude and (groups is None or a.group in groups))

    def in_order(self, *keys):
        """True if the keys were unlocked in exactly this order (a chain)."""
        order = {k: i for i, k in enumerate(self.save['unlocked'])}
        return all(k in order for k in keys) and [order[k] for k in keys] == sorted(order[k] for k in keys)

    @property
    def count(self):
        return sum(1 for a in self.catalog if a.key in self.done)

    def unlock(self, achievement, quiet=False):
        if achievement.key in self.done:
            return
        self.done.add(achievement.key)
        self.save.set(unlocked=self.save['unlocked'] + [achievement.key])
        if not quiet:
            self.queue.append(achievement)
        if self.game is not None:
            self.game.note_unlock(achievement)       # the session history wants to know
            self.emit('unlock', self.game)           # lets "meta" achievements react

    def emit(self, event, game, **data):
        for a in self.by_event.get(event, ()):
            if a.key not in self.done and (a.test is None or a.test(game, **data)):
                self.unlock(a)

    def grant_retroactive(self):
        """Silently credit achievements the existing save file already proves."""
        for a in self.catalog:
            if a.retro and a.key not in self.done and a.retro(self.save):
                self.unlock(a, quiet=True)


def make_locked_icon(font):
    s = pygame.Surface((42, 42), pygame.SRCALPHA)
    pygame.draw.circle(s, DARK, (21, 21), 21)
    pygame.draw.circle(s, (132, 120, 128), (21, 21), 19)
    pygame.draw.circle(s, (104, 92, 106), (21, 21), 15)
    mark = font.render('?', 3, WHITE, outline=DARK)
    s.blit(mark, mark.get_rect(center=(21, 21)))
    return s


def make_empty_icon(font):
    """The grey badge shown for a run too short to earn a medal."""
    s = pygame.Surface((42, 42), pygame.SRCALPHA)
    pygame.draw.circle(s, DARK, (21, 21), 21)
    pygame.draw.circle(s, (150, 138, 142), (21, 21), 19)
    pygame.draw.circle(s, (120, 108, 118), (21, 21), 15)
    mark = font.render('-', 3, WHITE, outline=DARK)
    s.blit(mark, mark.get_rect(center=(21, 21)))
    return s


ROW_H, HEAD_H, ROW_GAP, ACH_STEP = 60, 30, 8, 68


def _build_ach_items():
    """Static layout of the achievements page: group headers and rows."""
    items, y = [], 0
    for code, title in GROUPS:
        items.append(('head', (code, title), y, HEAD_H))
        y += HEAD_H + ROW_GAP
        for a in ACH_BY_GROUP[code]:
            items.append(('row', a, y, ROW_H))
            y += ROW_H + ROW_GAP
    return items, y - ROW_GAP


ACH_ITEMS, ACH_CONTENT_H = _build_ach_items()
ACH_WIDEST = max(max(len(a.hint), len(a.desc)) for a in ACHIEVEMENTS)


# ---------------------------------------------------------------------------
# Session history helpers. One entry per run:
#   {'n': run number, 'start': epoch seconds, 'secs': time in the air,
#    'score': int, 'ach': [achievement keys unlocked during the run], 'best': new best?}
# ---------------------------------------------------------------------------
def clean_history(raw):
    """Keep only well-formed entries (the save file is plain JSON anyone can edit)."""
    out = []
    for e in raw if isinstance(raw, list) else ():
        try:
            start = float(e['start'])
            if not 86400 < start < 4e9:
                continue
            out.append({'n': int(e['n']), 'start': start,
                        'secs': min(max(0.0, float(e['secs'])), 359999.0),
                        'score': max(0, int(e['score'])),
                        'ach': [k for k in (e.get('ach') if isinstance(e.get('ach'), list) else [])
                                if isinstance(k, str)],
                        'best': bool(e.get('best', False))})
        except (KeyError, TypeError, ValueError, AttributeError, OverflowError):
            continue
    return out[:HISTORY_MAX]


def fmt_duration(secs):
    secs = int(round(secs))
    hours, rest = divmod(secs, 3600)
    minutes, seconds = divmod(rest, 60)
    return f'{hours}:{minutes:02d}:{seconds:02d}' if hours else f'{minutes}:{seconds:02d}'


def fmt_clock(stamp):
    return time.strftime('%H:%M', time.localtime(stamp))


def day_of(stamp):
    return time.localtime(stamp)[:3]                    # (year, month, day), local time


def day_title(day):
    now = time.time()
    if day == day_of(now):
        return 'TODAY - %02d/%02d' % (day[2], day[1])
    if day == day_of(now - DAY):
        return 'YESTERDAY - %02d/%02d' % (day[2], day[1])
    return '%02d/%02d/%d' % (day[2], day[1], day[0])


def history_ach_lines(entry):
    """Achievements to list under a run; a trailing int means '+N more'."""
    found = [ACH_BY_KEY[k] for k in entry['ach'] if k in ACH_BY_KEY]
    if len(found) > HIST_ACH_MAX:
        return found[:HIST_ACH_MAX - 1] + [len(found) - (HIST_ACH_MAX - 1)]
    return found


def build_history_items(entries):
    """Static layout of the history page: summary, day headers and run cards."""
    if not entries:
        return [], 0
    per_day = Counter(day_of(e['start']) for e in entries)
    items, y, last_day = [('sum', None, 0, HIST_SUM_H)], HIST_SUM_H + ROW_GAP, None
    for e in entries:
        day = day_of(e['start'])
        if day != last_day:
            items.append(('head', (day, per_day[day]), y, HEAD_H))
            y += HEAD_H + ROW_GAP
            last_day = day
        lines = len(history_ach_lines(e))
        height = HIST_TOP_H + (HIST_CAP_H + lines * HIST_ACH_H + 4 if lines else 0)
        items.append(('card', e, y, height))
        y += height + ROW_GAP
    return items, y - ROW_GAP


# ---------------------------------------------------------------------------
# The game
# ---------------------------------------------------------------------------
# ---------------------------------------------------------------------------
# Combo system
#   ComboManager     counts consecutive passes, finds tier thresholds
#   ScoreManager     the single formula that turns a pass into arcade points
#   ComboStatistics  per-run numbers (shown on the game-over screen)
#   ComboAudio       which cue to play (never more than one per pass)
#   ComboEffects     popups, particles, flash, HUD pulse
#   ComboSystem      glues them together; the Game only talks to this class
# The classic score (pipes passed) is NOT changed: it still drives the speed ramp,
# moving pipes, day/night, medals and every older achievement. Combo points are a
# separate arcade total with their own best.
# ---------------------------------------------------------------------------
PassResult = namedtuple('PassResult', 'base multiplier bonus precise points')


class ComboManager:
    """Counts consecutive pipe passes and detects tier thresholds."""

    def __init__(self, tiers=COMBO_TIERS):
        self.tiers = tuple(sorted(tiers, key=lambda t: t.combo))
        self.count = 0
        self.index = -1

    def reset(self):
        self.count = 0
        self.index = -1

    @property
    def tier(self):
        return self.tiers[self.index] if self.index >= 0 else None

    @property
    def multiplier(self):
        return self.tiers[self.index].mult if self.index >= 0 else 1

    def register_pass(self):
        """Count one pass. Returns the tier that was just reached, or None."""
        self.count += 1
        index = self.index
        while index + 1 < len(self.tiers) and self.count >= self.tiers[index + 1].combo:
            index += 1
        if index != self.index:
            self.index = index
            return self.tiers[index]
        return None

    def break_combo(self):
        final = self.count
        self.reset()
        return final


class ScoreManager:
    """The only place where arcade points are calculated."""

    @staticmethod
    def is_precise(bird_cy, gap_top, gap):
        """True when the bird's centre is within PERFECT_ZONE of the real gap centre."""
        return abs(bird_cy - (gap_top + gap / 2.0)) <= gap * PERFECT_ZONE

    @staticmethod
    def calculate(multiplier, precise):
        bonus = PERFECT_PASS_BONUS if precise else 0
        return PassResult(BASE_PASS_POINTS, multiplier, bonus, precise,
                          BASE_PASS_POINTS * multiplier + bonus)


class ComboStatistics:
    """Numbers for the current run. 'points' here is the single source of truth."""

    def __init__(self):
        self.reset()

    def reset(self):
        self.best_combo = 0
        self.passes = 0
        self.perfects = 0
        self.bonus = 0                 # points earned above the plain base score
        self.best_mult = 1
        self.points = 0
        self.final_combo = 0           # the streak that was running when the bird died
        self.new_best_points = False

    def record(self, combo, result):
        self.passes += 1
        self.points += result.points
        self.bonus += result.points - result.base
        if result.precise:
            self.perfects += 1
        self.best_combo = max(self.best_combo, combo)
        self.best_mult = max(self.best_mult, result.multiplier)


class ComboAudio:
    """One cue per pass at most: tier cue > perfect cue > nothing (the normal 'point' plays anyway)."""

    def __init__(self, game):
        self.game = game
        self.last_cue = -99.0

    def reset(self):
        self.last_cue = -99.0

    def on_pass(self, tier, precise):
        cue = tier.cue if tier is not None else ('perfect' if precise else None)
        if cue is not None:
            self.game.audio.play(cue)           # honours the mute setting; never raises
            self.last_cue = self.game.ui_t

    def recent(self, window=0.8):
        return self.game.ui_t - self.last_cue < window


class _Floating:
    __slots__ = ('image', 'x', 'y', 'age', 'life', 'rise')

    def __init__(self, image, x, y, life, rise):
        self.image, self.x, self.y = image, x, y
        self.age, self.life, self.rise = 0.0, life, rise


class ComboEffects:
    """Popups, particles, the max-combo flash and the HUD pulse. Delta-time driven; it is only
    updated from Game.update(), which does not run while the game is paused."""

    POPUP_LIFE = 1.6
    FLASH_TIME = 0.35

    def __init__(self, game):
        self.game = game
        self.reset()

    def reset(self):
        self.popup = None              # [image, age] the milestone banner
        self.floats = []               # "+20" / "PERFECT +5"
        self.notice = None             # "COMBO LOST"
        self.flash = 0.0
        self.flash_peak = 0
        self.bump = 0.0

    def shift(self, dy):
        for item in self.floats:
            item.y += dy
        if self.notice is not None:
            self.notice.y += dy

    # -- building blocks --------------------------------------------------------
    def _text(self, text, scale, top, bottom, glow=None):
        f = self.game.font
        main = f.render(text, scale, gradient=(top, bottom), outline=DARK, shadow=(60, 40, 52))
        if glow is None:
            return main.copy()
        pad = 4
        surface = pygame.Surface((main.get_width() + 2 * pad, main.get_height() + 2 * pad), pygame.SRCALPHA)
        halo = f.render(text, scale, glow, outline=glow).copy()
        halo.fill((255, 255, 255, 120), special_flags=pygame.BLEND_RGBA_MULT)
        for dx, dy in ((-3, 0), (3, 0), (0, -3), (0, 3), (0, 0)):
            surface.blit(halo, (pad + dx, pad + dy))
        surface.blit(main, (pad, pad))
        return surface

    def _add_float(self, image, x, y, life, rise):
        if len(self.floats) >= 6:               # never let the screen fill up with text
            del self.floats[0]
        self.floats.append(_Floating(image, x, y, life, rise))

    def _burst(self, x, y, count, colors, speed, up=True):
        add = self.game.particles.add
        for _ in range(count):
            ang = random.uniform(-math.pi * 0.95, -math.pi * 0.05) if up else random.uniform(0, math.tau)
            v = random.uniform(speed * 0.5, speed)
            add(x, y, math.cos(ang) * v, math.sin(ang) * v, random.uniform(0.4, 0.75),
                random.choice(colors), random.choice((4, 6, 6, 8)), gravity=260, drag=2.2)

    # -- events -----------------------------------------------------------------
    def on_pass(self, bird, result, tier):
        f = self.game.font
        cx, cy = bird.center
        if result.multiplier > 1:
            top, bottom = (tier or COMBO_TIERS[0]).top, (tier or COMBO_TIERS[0]).bottom
            image = self._text('+%d' % (result.base * result.multiplier), 3, top, bottom)
        else:
            image = f.render('+%d' % result.base, 2, COMBO_GOLD, outline=DARK).copy()
        self._add_float(image, cx, cy - 34, 0.8, 38)
        if result.precise:
            image = self._text('PERFECT +%d' % result.bonus, 2, PERFECT_COLORS[0], PERFECT_COLORS[1])
            self._add_float(image, cx, cy - 74, 0.95, 34)
            self._burst(cx, cy, 8, (PERFECT_COLORS[0], PERFECT_COLORS[1], WHITE), 230, up=False)
        self.bump = 0.14
        if tier is None:
            return
        scale = 2
        for candidate in (4, 3, 2):                  # biggest text that still fits the window
            width = f.render('%s X%d' % (tier.label, tier.mult), candidate).get_width()
            if width * 1.3 <= self.game.disp.width - 16:
                scale = candidate
                break
        image = self._text('%s X%d' % (tier.label, tier.mult), scale, tier.top, tier.bottom, tier.glow)
        self.popup = [image, 0.0]
        colors = (tier.top, tier.bottom, WHITE) if tier.glow is None else (tier.top, tier.glow, WHITE)
        self._burst(cx, cy, tier.burst, colors, 120 + 40 * tier.mult, up=tier.flash == 0)
        if tier.flash:
            self.flash = self.FLASH_TIME
            self.flash_peak = tier.flash

    def on_break(self, count, bird):
        if self.popup is not None:                   # let the banner fade out quickly, not pop away
            self.popup[1] = max(self.popup[1], self.POPUP_LIFE - 0.25)
        if count < COMBO_LOST_MIN:
            return
        f, d = self.game.font, self.game.disp
        lost = f.render('COMBO LOST', 2, (255, 176, 176), outline=DARK, shadow=(60, 40, 52))
        streak = f.render('%d IN A ROW' % count, 1, WHITE, outline=DARK)
        image = pygame.Surface((max(lost.get_width(), streak.get_width()),
                                lost.get_height() + streak.get_height() + 2), pygame.SRCALPHA)
        image.blit(lost, lost.get_rect(midtop=(image.get_width() // 2, 0)))
        image.blit(streak, streak.get_rect(midtop=(image.get_width() // 2, lost.get_height() + 2)))
        x = clamp(bird.center[0], image.get_width() // 2 + 8, d.width - image.get_width() // 2 - 8)
        self.notice = _Floating(image, x, d.ground_y - 74, 1.5, 0)

    # -- per frame ----------------------------------------------------------------
    def update(self, dt):
        if self.popup is not None:
            self.popup[1] += dt
            if self.popup[1] >= self.POPUP_LIFE:
                self.popup = None
        if self.floats:
            for item in self.floats:
                item.age += dt
            self.floats = [item for item in self.floats if item.age < item.life]
        if self.notice is not None:
            self.notice.age += dt
            if self.notice.age >= self.notice.life:
                self.notice = None
        if self.flash > 0:
            self.flash = max(0.0, self.flash - dt)
        if self.bump > 0:
            self.bump = max(0.0, self.bump - dt)

    def draw_flash(self, surface):
        if self.flash > 0:
            alpha = self.flash_peak * (self.flash / self.FLASH_TIME) ** 2
            surface.blit(self.game.overlay('combo_flash', COMBO_FLASH_COLOR, alpha), (0, 0))

    def draw(self, surface):
        d = self.game.disp
        if self.popup is not None:
            image, age = self.popup
            life = self.POPUP_LIFE
            k = ease_out_elastic(clamp(age / 0.55, 0, 1))
            if age < 0.55:
                image = pygame.transform.scale(image, (max(1, int(image.get_width() * k)),
                                                       max(1, int(image.get_height() * k))))
            alpha = min(1.0, age / 0.08)
            if age > life - 0.5:
                alpha = min(alpha, (life - age) / 0.5)
            image.set_alpha(int(255 * clamp(alpha, 0, 1)))
            y = int(d.ground_y * 0.37) - 24 * ease_out_cubic(clamp(age / life, 0, 1))      # clear of the score and combo line
            surface.blit(image, image.get_rect(center=(d.width // 2, round(y))))
        for item in self.floats:
            fade = 1.0 if item.age < item.life * 0.45 else 1.0 - (item.age - item.life * 0.45) / (item.life * 0.55)
            item.image.set_alpha(int(255 * clamp(fade, 0, 1)))
            y = item.y - item.rise * ease_out_cubic(item.age / item.life)
            surface.blit(item.image, item.image.get_rect(center=(round(item.x), round(y))))
        n = self.notice
        if n is not None:
            fade = min(1.0, n.age / 0.25, (n.life - n.age) / 0.45)
            n.image.set_alpha(int(255 * clamp(fade, 0, 1)))
            surface.blit(n.image, n.image.get_rect(center=(round(n.x), round(n.y))))


class ComboSystem:
    """Facade used by the Game. With enabled=False every method does nothing."""

    def __init__(self, game, enabled=COMBO_ENABLED):
        self.game = game
        self.enabled = enabled
        self.manager = ComboManager()
        self.scorer = ScoreManager()
        self.stats = ComboStatistics()
        self.audio = ComboAudio(game)
        self.fx = ComboEffects(game)
        self._summary = None

    def reset(self):
        self.manager.reset()
        self.stats.reset()
        self.audio.reset()
        self.fx.reset()
        self._summary = None

    def on_pass(self, pair, bird):
        """Called once per scored obstacle. Returns the tier reached on this pass (or None)."""
        if not self.enabled or pair.paid:
            return None
        pair.paid = True
        tier = self.manager.register_pass()
        precise = self.scorer.is_precise(bird.center[1], pair.gap_top, pair.gap)
        result = self.scorer.calculate(self.manager.multiplier, precise)
        self.stats.record(self.manager.count, result)
        self.audio.on_pass(tier, precise)
        self.fx.on_pass(bird, result, tier)
        self.game.emit('combo', combo=self.manager.count, multiplier=result.multiplier)
        if precise:
            self.game.emit('perfect', count=self.stats.perfects)
        return tier

    def on_death(self):
        """The run is over: break the combo, keep the final numbers, store the bests."""
        if not self.enabled:
            return
        final = self.manager.break_combo()
        stats, saved = self.stats, self.game.stats
        stats.final_combo = final
        previous = _as_int(saved.get('best_points'))
        stats.new_best_points = stats.points > previous
        saved['best_points'] = max(previous, stats.points)
        saved['best_combo'] = max(_as_int(saved.get('best_combo')), stats.best_combo)
        self.fx.on_break(final, self.game.bird)

    def update(self, dt):
        if self.enabled:
            self.fx.update(dt)

    def shift(self, dy):
        self.fx.shift(dy)

    def cue_recent(self):
        return self.enabled and self.audio.recent()

    # -- drawing ----------------------------------------------------------------
    def draw_flash(self, surface):
        if self.enabled:
            self.fx.draw_flash(surface)

    def draw_fx(self, surface):
        if self.enabled:
            self.fx.draw(surface)

    def draw_hud(self, surface):
        """A small line under the score: COMBO n Xm, and the arcade points."""
        if not self.enabled:
            return
        g = self.game
        f, cx = g.font, g.disp.width // 2
        top = 50 + g.assets.numbers[0].get_height() + 14
        count = self.manager.count
        if count >= 2:
            tier = self.manager.tier
            color = tier.bottom if tier else COMBO_GOLD
            pulse = self.fx.bump > 0.07
            text = 'COMBO %d' % count
            if tier:
                text += '  X%d' % tier.mult
            image = f.render(text, 2, WHITE if pulse else color, outline=DARK)
            surface.blit(image, image.get_rect(midtop=(cx, top - (2 if pulse else 0))))
        if self.stats.points:
            image = f.render('%d PTS' % self.stats.points, 1, (255, 236, 160), outline=DARK)
            surface.blit(image, image.get_rect(midtop=(cx, top + 22)))

    def draw_summary(self, surface, rect, t, start):
        """The game-over statistics card; fades in once the score panel is up."""
        if not self.enabled:
            return
        k = ease_out_cubic(clamp((t - start) / 0.4, 0, 1))
        if k <= 0:
            return
        if self._summary is None:
            self._summary = self._build_summary()
        self._summary.set_alpha(int(255 * k))
        surface.blit(self._summary, (rect.x, rect.y + round((1 - k) * 14)))

    def _build_summary(self):
        f, s = self.game.font, self.stats
        w, h = PANEL_W, COMBO_CARD_H
        card = pygame.Surface((w, h), pygame.SRCALPHA)
        pygame.draw.rect(card, DARK, (0, 0, w, h), border_radius=6)
        pygame.draw.rect(card, SAND, (2, 2, w - 4, h - 4), border_radius=5)
        pygame.draw.rect(card, (196, 186, 118), (10, h // 2 - 1, w - 20, 2))
        cells = (('COMBO', str(s.best_combo)), ('PASSES', str(s.passes)), ('PERFECT', str(s.perfects)),
                 ('BONUS', '+%d' % s.bonus), ('MULT', 'X%d' % s.best_mult), ('POINTS', str(s.points)))
        col_w = (w - 12) // 3
        for i, (label, value) in enumerate(cells):
            row, col = divmod(i, 3)
            cx, y = 6 + col * col_w + col_w // 2, 7 + row * 35
            if label == 'POINTS' and s.new_best_points:
                name = f.render('NEW BEST', 1, WHITE, outline=(200, 40, 40))
            else:
                name = f.render(label, 1, (226, 92, 34))
            card.blit(name, name.get_rect(midtop=(cx, y)))
            for scale in (2, 1):
                number = f.render(value, scale, WHITE, outline=DARK)
                if number.get_width() <= col_w - 4:
                    break
            card.blit(number, number.get_rect(midtop=(cx, y + 10)))
        return card


def _as_int(value):
    return value if isinstance(value, int) and not isinstance(value, bool) and value >= 0 else 0


# ---------------------------------------------------------------------------
# Ghost replay
#   FlightRecorder  samples the player's flight at a fixed rate of GAMEPLAY time
#   FlightReplay    a finished flight: validated data + interpolation
#   ReplayStorage   atomic, validated save/load of the recording (one small file)
#   GhostSettings   the user's options, kept inside the normal save file
#   GhostRenderer   tinted, glowing ghost sprites (cached) and trail dots
#   GhostSystem     glue: recording, playback clock, comparison notes, drawing
# The ghost never takes part in physics, collisions, scoring or achievements, and it
# uses its own random generator so it cannot change the game's random sequence.
#
# Recording format (JSON, version 1):
#   v, hz, n         format version, samples per second, number of samples
#   dur              flight length in milliseconds (gameplay time)
#   score, skin      pipes passed, name of the bird that flew it
#   phys             [GRAVITY, FLAP_SPEED, TERMINAL_SPEED]; a recording made with other
#                    physics is ignored instead of being shown misleadingly
#   marks            [[ms, points], ...] one entry per pipe passed
#   crc, data        CRC32 of the raw bytes, and base64(zlib(raw)) where raw =
#                    n x int16 height + n x int16 angle + n x uint8 wing frame
# Heights are pixels relative to where the run started (positive = down) in 1/16 px,
# angles are 1/16 degree. The bird's x position never changes in this game (the world
# scrolls), so it is not stored: the ghost is drawn at the live bird's x.
# ---------------------------------------------------------------------------
class FlightReplay:
    """A finished flight. Time is gameplay seconds (it does not advance while paused)."""

    def __init__(self, dy, angle, frame, duration, score, skin, marks_t, marks_pts, hz=REPLAY_HZ):
        self.dy, self.angle, self.frame = dy, angle, frame
        self.duration, self.score, self.skin, self.hz = duration, score, skin, hz
        self.marks_t, self.marks_pts = marks_t, marks_pts
        self.top = min(dy) / 16.0                       # highest point reached, relative to the start

    def sample(self, t):
        """(height offset in px, angle in degrees, wing frame) at gameplay time t."""
        n = len(self.dy)
        if t <= 0:
            i, f = 0, 0.0
        elif t >= self.duration:
            i, f = n - 2, 1.0
        else:
            pos = t * self.hz
            i = int(pos)
            if i >= n - 2:                              # the last segment ends exactly at 'duration'
                i = n - 2
                start = i / self.hz
                span = self.duration - start
                f = (t - start) / span if span > 1e-9 else 1.0
            else:
                f = pos - i
        dy = (self.dy[i] + (self.dy[i + 1] - self.dy[i]) * f) / 16.0
        angle = (self.angle[i] + (self.angle[i + 1] - self.angle[i]) * f) / 16.0
        return dy, angle, self.frame[i + 1 if f >= 0.5 else i]

    def fits(self, anchor_y):
        """False if this flight would leave the top of the current window (misleading ghost)."""
        return anchor_y + self.top >= -GHOST_FIT_MARGIN


def encode_replay(replay):
    n = len(replay.dy)
    raw = (struct.pack('<%dh' % n, *replay.dy) + struct.pack('<%dh' % n, *replay.angle)
           + bytes(replay.frame))
    return {'v': REPLAY_VERSION, 'hz': replay.hz, 'n': n, 'dur': int(round(replay.duration * 1000)),
            'score': replay.score, 'skin': replay.skin, 'phys': [GRAVITY, FLAP_SPEED, TERMINAL_SPEED],
            'marks': [[int(round(t * 1000)), p] for t, p in zip(replay.marks_t, replay.marks_pts)],
            'crc': zlib.crc32(raw) & 0xFFFFFFFF,
            'data': base64.b64encode(zlib.compress(raw, 9)).decode('ascii')}


def _int(value, low, high):
    if isinstance(value, bool) or not isinstance(value, int) or not low <= value <= high:
        raise ValueError('bad integer')
    return value


def decode_replay(obj):
    """Rebuild and validate a recording. Raises ValueError (or a related error) if anything is off."""
    if not isinstance(obj, dict) or obj.get('v') != REPLAY_VERSION:
        raise ValueError('unknown version')
    hz = _int(obj.get('hz'), 1, 240)
    n = _int(obj.get('n'), 2, REPLAY_MAX_SECONDS * hz + 2)
    dur = _int(obj.get('dur'), 1, REPLAY_MAX_SECONDS * 1000) / 1000.0
    score = _int(obj.get('score'), 1, 100000)
    skin = obj.get('skin')
    phys = obj.get('phys')
    if not isinstance(skin, str) or not isinstance(phys, list) or len(phys) != 3:
        raise ValueError('bad header')
    if any(abs(float(a) - b) > 1e-6 for a, b in zip(phys, (GRAVITY, FLAP_SPEED, TERMINAL_SPEED))):
        raise ValueError('recorded with different physics')
    if not (n - 2) / hz - 0.001 < dur <= (n - 1) / hz + 0.001:       # 1 ms: the duration is stored rounded
        raise ValueError('duration does not match the sample count')
    raw = zlib.decompress(base64.b64decode(obj.get('data', ''), validate=True), 0, n * 5 + 1)
    if len(raw) != n * 5 or zlib.crc32(raw) & 0xFFFFFFFF != obj.get('crc'):
        raise ValueError('damaged data')
    dy = array('h', struct.unpack('<%dh' % n, raw[:2 * n]))
    angle = array('h', struct.unpack('<%dh' % n, raw[2 * n:4 * n]))
    frame = bytearray(raw[4 * n:])
    if max(frame) > 3 or any(abs(a) > 90 * 16 + 400 for a in angle):
        raise ValueError('values out of range')
    marks = obj.get('marks')
    if not isinstance(marks, list) or len(marks) != score:
        raise ValueError('bad score marks')
    marks_t, marks_pts, last_t, last_p = [], [], 0, 0
    for entry in marks:
        t, p = _int(entry[0], 0, int(dur * 1000) + 1), _int(entry[1], 0, 10 ** 9)
        if t < last_t or p < last_p:
            raise ValueError('marks out of order')
        marks_t.append(t / 1000.0)
        marks_pts.append(p)
        last_t, last_p = t, p
    return FlightReplay(dy, angle, frame, dur, score, skin, marks_t, marks_pts, hz)


class ReplayStorage:
    """Loads and saves the personal-best recording. Disk is touched at launch and when a new
    best is set, never per frame. A new file is validated before the old one is replaced."""

    ERRORS = (OSError, ValueError, TypeError, KeyError, IndexError, OverflowError,
              zlib.error, struct.error)

    def __init__(self, path):
        self.path = Path(path)
        self.tmp = self.path.with_name(self.path.name + '.tmp')
        self.bak = self.path.with_name(self.path.name + '.bak')

    def _read(self, path):
        try:
            return decode_replay(json.loads(path.read_text(encoding='utf-8')))
        except self.ERRORS:
            return None

    def load(self):
        """The stored best, falling back to the previous one; None if there is no valid recording."""
        return self._read(self.path) or self._read(self.bak)

    def save(self, replay):
        try:
            text = json.dumps(encode_replay(replay), separators=(',', ':'))
            decode_replay(json.loads(text))                       # 1. the data itself is valid
            self.tmp.write_text(text, encoding='utf-8')
            if self._read(self.tmp) is None:                      # 2. what reached the disk is valid
                raise ValueError('verification failed')
            if self._read(self.path) is not None:                 # 3. keep the old best as a fallback
                os.replace(str(self.path), str(self.bak))
            os.replace(str(self.tmp), str(self.path))             # 4. swap in the new one
            return True
        except self.ERRORS:
            try:
                self.tmp.unlink()
            except OSError:
                pass
            return False


class FlightRecorder:
    """Samples the bird every 1/REPLAY_HZ seconds of gameplay time (not per frame): the state at the
    end of each frame is interpolated onto the fixed grid, so FPS changes do not matter."""

    def __init__(self):
        self.active = False
        self.t = 0.0                                  # gameplay time since the first flap

    def begin(self, bird, skin_name):
        self.t = 0.0
        self.y0 = bird.y
        self.skin = skin_name
        self.interval = 1.0 / REPLAY_HZ
        self.max_samples = REPLAY_MAX_SECONDS * REPLAY_HZ
        self.dy, self.angle, self.frame = array('h'), array('h'), bytearray()
        self.marks_t, self.marks_pts = [], []
        self.prev = (0.0, bird.angle, bird.frame)
        self.truncated = False
        self.active = True
        self._push(*self.prev)
        self.next_t = self.interval

    def _push(self, dy, angle, frame):
        self.dy.append(int(clamp(round(dy * 16), -32000, 32000)))
        self.angle.append(int(clamp(round(angle * 16), -32000, 32000)))
        self.frame.append(frame)

    def advance(self, dt, bird):
        t0 = self.t
        self.t = t0 + dt
        if not self.active:
            return
        cur = (bird.y - self.y0, bird.angle, bird.frame)
        prev = self.prev
        while self.next_t <= self.t + 1e-9:
            if len(self.dy) >= self.max_samples:
                self.truncated, self.active = True, False
                return
            k = clamp((self.next_t - t0) / dt, 0.0, 1.0) if dt > 0 else 1.0
            self._push(prev[0] + (cur[0] - prev[0]) * k, prev[1] + (cur[1] - prev[1]) * k,
                       cur[2] if k >= 0.5 else prev[2])
            self.next_t += self.interval
        self.prev = cur

    def mark(self, t, points):
        if self.active:
            self.marks_t.append(t)
            self.marks_pts.append(points)

    def finish(self, score):
        """Close the recording at the moment of the crash. Returns a FlightReplay or None."""
        if not self.active:
            return None
        self.active = False
        if abs((self.next_t - self.interval) - self.t) > 1e-9:    # the crash is between grid points
            self._push(*self.prev)
        n = len(self.dy)
        if n < 2 or self.t <= 0 or score < 1 or len(self.marks_t) != score:
            return None
        marks_t = [min(m, self.t) for m in self.marks_t]
        return FlightReplay(self.dy, self.angle, self.frame, self.t, score, self.skin,
                            marks_t, list(self.marks_pts))


class GhostSettings:
    """The user's ghost options, stored under 'ghost' in the normal save file."""
    DEFAULTS = {'enabled': True, 'opacity': 40, 'color': 'cyan', 'trail': True, 'glow': True, 'notes': True}

    def __init__(self, save):
        self.save = save
        self.values = dict(self.DEFAULTS)
        raw = save['ghost']
        for key, default in self.DEFAULTS.items():
            value = raw.get(key, default) if isinstance(raw, dict) else default
            if self._valid(key, value):
                self.values[key] = value
        save.data['ghost'] = self.values              # edited in place, written by save.set()

    @staticmethod
    def _valid(key, value):
        if key == 'opacity':
            return isinstance(value, int) and not isinstance(value, bool) and value in GHOST_OPACITY_STEPS
        if key == 'color':
            return value in dict(GHOST_COLORS)
        return isinstance(value, bool)

    def set(self, key, value):
        if key in self.DEFAULTS and self._valid(key, value):
            self.values[key] = value
            self.save.set()

    @property
    def enabled(self):
        return self.values['enabled']

    @property
    def trail(self):
        return self.values['trail']

    @property
    def glow(self):
        return self.values['glow']

    @property
    def notes(self):
        return self.values['notes']

    @property
    def rgb(self):
        return dict(GHOST_COLORS)[self.values['color']]

    @property
    def alpha(self):
        return int(255 * self.values['opacity'] / 100)


class GhostRenderer:
    """Builds the translucent, tinted ghost sprite once per (frame, angle, opacity) and caches it."""
    HALO = ((-2, 0), (2, 0), (0, -2), (0, 2), (-1, -1), (1, -1), (-1, 1), (1, 1))

    def __init__(self):
        self.cache, self.dots = {}, {}

    def image(self, skin, frame, angle, rgb, alpha, glow):
        step = int(round(angle / 4.0)) * 4                      # same 4 degree steps as the real bird
        alpha = min(255, (int(alpha) + 4) // 8 * 8)
        if alpha <= 0:
            return None
        key = (skin.name, frame, step, rgb, alpha, glow)
        image = self.cache.get(key)
        if image is None:
            base = skin.frames[min(frame, len(skin.frames) - 1)]
            if step:
                base = pygame.transform.rotate(base, step)
            pad = 3 if glow else 0
            image = pygame.Surface((base.get_width() + 2 * pad, base.get_height() + 2 * pad), pygame.SRCALPHA)
            if glow:
                halo = base.copy()                              # flat silhouette in the ghost colour
                halo.fill((0, 0, 0, 255), special_flags=pygame.BLEND_RGBA_MULT)
                halo.fill(tuple(rgb) + (0,), special_flags=pygame.BLEND_RGBA_ADD)
                halo.fill((255, 255, 255, 80), special_flags=pygame.BLEND_RGBA_MULT)
                for dx, dy in self.HALO:
                    image.blit(halo, (pad + dx, pad + dy))
            body = base.copy()
            body.fill((150, 150, 150, 255), special_flags=pygame.BLEND_RGBA_MULT)      # a little dimmer
            body.fill((int(rgb[0] * 0.42), int(rgb[1] * 0.42), int(rgb[2] * 0.42), 0),
                      special_flags=pygame.BLEND_RGB_ADD)                              # wash towards the tint
            image.blit(body, (pad, pad))
            image.fill((255, 255, 255, alpha), special_flags=pygame.BLEND_RGBA_MULT)
            if len(self.cache) > 600:
                self.cache.clear()
            self.cache[key] = image
        return image

    def dot(self, rgb, size, level):
        key = (rgb, size, level)
        image = self.dots.get(key)
        if image is None:
            image = pygame.Surface((size, size), pygame.SRCALPHA)
            image.fill(tuple(rgb) + ((150, 110, 70, 36)[level],))
            self.dots[key] = image
        return image


class GhostPlayer:
    """One ghost being played back in the current run (the architecture allows several)."""
    __slots__ = ('replay', 'anchor_y', 'skin', 'out_t')

    def __init__(self, replay, anchor_y, skin):
        self.replay, self.anchor_y, self.skin = replay, anchor_y, skin
        self.out_t = 0.0                              # time spent fading out after the ghost's flight ended


class GhostSystem:
    NOTE_COLORS = {'ahead': (150, 255, 214), 'behind': (214, 224, 240), 'record': (255, 226, 92)}

    def __init__(self, game, storage=None):
        self.game = game
        self.settings = GhostSettings(game.save)
        self.storage = storage or ReplayStorage(GHOST_PATH)
        self.best = self.storage.load()               # the only read; nothing touches the disk per frame
        self.recorder = FlightRecorder()
        self.renderer = GhostRenderer()
        self.rng = random.Random(20261122)            # private: never disturbs the game's own random numbers
        self.notes_cache = {}
        self.reset()

    @property
    def clock(self):
        return self.recorder.t

    def reset(self):
        self.player = None
        self.run_over = False
        self.sub = 0.0                                # time already consumed inside the current frame
        self.trail = []
        self.trail_acc = 0.0
        self.note = None
        self.note_cool = 0.0
        self.last_state = 0
        self.recorder.active = False
        self.recorder.t = 0.0

    def find_skin(self, name):
        return next((s for s in self.game.assets.skins if s.name == name), None)

    # -- run lifecycle ----------------------------------------------------------
    def begin_run(self):
        g = self.game
        self.reset()
        self.recorder.begin(g.bird, g.bird.skin.name)
        best = self.best
        if best is not None and best.fits(g.bird.y):
            self.player = GhostPlayer(best, g.bird.y, self.find_skin(best.skin) or g.bird.skin)

    def advance(self, dt):
        """Called once per frame of actual flight (never while paused) with the frame's gameplay time."""
        self.sub = 0.0
        self.recorder.advance(dt, self.game.bird)
        p = self.player
        if p is not None and self.settings.enabled and self.settings.trail and not self.run_over \
                and self.clock < p.replay.duration:
            self.trail_acc += dt
            while self.trail_acc >= GHOST_TRAIL_EVERY:
                self.trail_acc -= GHOST_TRAIL_EVERY
                if len(self.trail) < 40:
                    x, y, _, _ = self.ghost_pos()
                    self.trail.append([x - 4 + self.rng.uniform(-1, 1), y + self.rng.uniform(-2, 2), 0.0])

    def on_pass(self):
        """A pipe was passed: remember when (for the replay) and compare with the ghost."""
        g = self.game
        points = g.combo.stats.points if g.combo.enabled else g.score * BASE_PASS_POINTS
        self.recorder.mark(self.recorder.t + self.sub, points)
        if not self.settings.notes:
            return
        n = g.score
        if g.best_before > 0 and n == g.best_before + 1:
            self.notify('NEW RECORD!', 'record', cooldown=0.0)
            return
        p = self.player
        if p is None or not self.settings.enabled or n < GHOST_NOTE_FROM or self.note_cool > 0:
            return
        ref = p.replay
        if n <= ref.score:                                   # compare points at the same pipe
            other = ref.marks_pts[n - 1]
            state = (points > other) - (points < other)
        else:                                                # the ghost has already crashed
            state = 1
        if state != 0 and state != self.last_state:
            self.last_state = state
            self.notify('AHEAD OF BEST' if state > 0 else 'BEHIND BEST', 'ahead' if state > 0 else 'behind')

    def on_run_end(self, new_best):
        """The bird just died. Finalise the recording and keep it only if it is a new best."""
        self.run_over = True
        replay = self.recorder.finish(self.game.score)
        if replay is not None and new_best:
            self.storage.save(replay)                        # validated; the old file survives a failure
            self.best = replay                               # the ghost of the next run

    def notify(self, text, kind, cooldown=GHOST_NOTE_COOLDOWN):
        self.note = [text, kind, 0.0]
        self.note_cool = cooldown

    def shift(self, dh):
        """The window changed height: the ghost moves with the bird (the ground is the anchor)."""
        if self.player is not None:
            self.player.anchor_y += dh
        for item in self.trail:
            item[1] += dh

    # -- per frame ----------------------------------------------------------------
    def ghost_pos(self):
        p, g = self.player, self.game
        dy, angle, frame = p.replay.sample(self.clock)
        half_h = p.skin.height / 2.0
        cx = g.bird.x + p.skin.width / 2.0
        cy = clamp(p.anchor_y + dy + half_h, half_h, g.disp.ground_y - half_h)
        return cx, cy, angle, frame

    def update(self, dt):
        p = self.player
        if p is not None and (self.run_over or self.clock >= p.replay.duration):
            p.out_t += dt
        if self.trail:
            drift = SCROLL_SPEED * self.game.speed_factor() * dt
            alive = []
            for item in self.trail:
                item[2] += dt
                if item[2] < GHOST_TRAIL_LIFE:
                    item[0] -= drift
                    alive.append(item)
            self.trail = alive
        if self.note is not None:
            self.note[2] += dt
            if self.note[2] >= 1.9:
                self.note = None
        if self.note_cool > 0:
            self.note_cool -= dt

    def draw(self, surface):
        g, p, s = self.game, self.player, self.settings
        if p is None or not s.enabled or g.state not in ('play', 'dying') or g.view != 'game':
            return
        rgb = s.rgb
        for x, y, age in self.trail:
            size = 4 if age < GHOST_TRAIL_LIFE * 0.5 else 2
            dot = self.renderer.dot(rgb, size, min(3, int(age / GHOST_TRAIL_LIFE * 4)))
            surface.blit(dot, (round(x) - size // 2, round(y) - size // 2))
        alpha = float(s.alpha)
        if self.clock < GHOST_FADE_IN:
            alpha *= self.clock / GHOST_FADE_IN
        if p.out_t > 0:
            alpha *= max(0.0, 1.0 - p.out_t / GHOST_FADE_OUT)
        if alpha < 4:
            return
        cx, cy, angle, frame = self.ghost_pos()
        image = self.renderer.image(p.skin, frame, angle, rgb, alpha, s.glow)
        if image is not None:
            surface.blit(image, image.get_rect(center=(round(cx), round(cy))))

    def draw_notice(self, surface):
        if self.note is None:
            return
        text, kind, age = self.note
        image = self.notes_cache.get((text, kind))
        if image is None:
            image = self.game.font.render(text, 2, self.NOTE_COLORS[kind], outline=DARK).copy()
            self.notes_cache[(text, kind)] = image
        g = self.game
        fade = min(1.0, age / 0.2, (1.9 - age) / 0.5)
        image.set_alpha(int(235 * clamp(fade, 0, 1)))
        y = 50 + g.assets.numbers[0].get_height() + 14 + 56 - 6 * ease_out_cubic(min(1.0, age / 1.9))     # under the score / combo / points lines
        surface.blit(image, image.get_rect(center=(g.disp.width // 2, round(y))))


class Game:
    def __init__(self):
        self.disp = Display()                       # the window must exist before convert()
        self.assets = Assets()
        self.disp.ground_h = self.assets.ground_h
        pygame.display.set_icon(self.assets.skins[0].frames[1])

        self.save = SaveData()
        self.achievements = Achievements(self.save, ACHIEVEMENTS)
        self.achievements.grant_retroactive()       # credit what the save already proves
        self.audio = Audio(self.save['muted'])
        self.font = PixelFont()
        self.backdrop = Backdrop(self.assets)
        self.pipe_art = PipeArt(self.assets)
        self.particles = Particles()
        self.combo = ComboSystem(self)
        self.ghost = GhostSystem(self)
        self.clock = pygame.time.Clock()

        self.panel_base = make_panel()
        self.medal_images = {kind: make_medal(kind) for kind in MEDAL_PALETTES}
        self.locked_icon = make_locked_icon(self.font)
        self.empty_medal = make_empty_icon(self.font)
        self.small_medals = {kind: self.shrink(img, 22) for kind, img in self.medal_images.items()}
        self._overlays = {}
        self._icon_bg = None
        self.canvas = None

        self.skin_index = clamp(self.save['skin'], 0, len(self.assets.skins) - 1)
        if not self.skin_ok(self.skin_index):
            self.skin_index = 0
        self.skins_seen = {i for i in self.save['skins_seen'] if isinstance(i, int)}
        self.skins_seen.add(self.skin_index)
        self.ground_offset = 0.0
        self.bg_offset = 0.0
        self.world_t = 0.0
        self.ui_t = 0.0
        self.night_mix = 0.0
        self.night_start = False
        self.night_target = False
        self.show_fps = False
        self.mouse_down = False
        self.bird = None
        self.paused = False
        self.view = 'game'                          # or 'achievements', 'history', 'settings', 'secret'
        self.set_sel = 0                            # selected row in the settings screen
        self.ach_scroll = 0.0
        self.ach_drag = None                        # (mouse y, scroll) while dragging the list
        self.toast = None                           # the achievement whose banner is showing
        self.toast_t = 0.0

        # Session history (see build_history_items)
        self.history = clean_history(self.save['history'])
        self.save.data['history'] = self.history
        self.hist_scroll = 0.0
        self.hist_drag = None
        self.hist_items = ([], 0)
        self.run_start = 0.0                        # wall-clock time of the first flap
        self.run_secs = 0.0                         # time in the air (pauses do not count)
        self.run_unlocks = []                       # achievements earned during the run
        self.last_run = None                        # the entry written when the run ended

        # Hidden-feature state (see the ACHIEVEMENTS events list)
        self.stats = self.save.data['stats']        # lifetime counters, stored in the save file
        self.dark_mode = False
        self.mirror = False
        self.session_runs = 0
        self.session_restarts = 0
        self.restart_streak = 0
        self.quick_streak = 0
        self.session_scores = []
        self.logo_clicks = 0
        self.title_clicks = 0
        self.tap_log = {}
        self.click_seq = []
        self.last_zone_click = -99.0
        self.key_seq = []
        self.last_input = 0.0
        self.title_rect = pygame.Rect(0, 0, 0, 0)
        self.phen = None                            # the hidden event in progress, if any
        self.sec = None                             # the "Other Side" screen state
        self.term_lines, self.term_buffer = [], ''
        self._dark = self._glow = None
        self._phantoms = {}
        self._orb_glow = None
        now = time.time()
        last = self.stats.get('last_open')
        gap = max(0.0, now - last) if isinstance(last, (int, float)) else 0.0
        self.launch_info = {'gap': gap, 'sessions': int(self.stats.get('sessions', 0)) + 1,
                            'prev_gap': float(self.stats.get('last_gap', 0)),
                            'prev_runs': int(self.stats.get('last_runs', 0))}
        self.stats.update(sessions=self.launch_info['sessions'], last_open=now, last_gap=gap, last_runs=0)

        self.backdrop.resize(self.disp.width, self.disp.height)
        self.pipe_art.ensure(self.disp.height)
        self.reset_round(first=True)

        self.achievements.game = self               # from now on unlocks can trigger meta achievements
        self.save.set()
        self.emit('launch', **self.launch_info)
        self.emit('unlock')

    # -- helpers ------------------------------------------------------------
    @staticmethod
    def shrink(image, size):
        try:
            return pygame.transform.smoothscale(image, (size, size))
        except ValueError:                          # not a 24/32-bit surface
            return pygame.transform.scale(image, (size, size))

    def quit(self):
        self.save.set()                             # keep the lifetime counters
        pygame.quit()
        sys.exit()

    def emit(self, event, **data):
        """Tell the achievement system something happened (see ACHIEVEMENTS)."""
        self.achievements.emit(event, self, **data)

    @property
    def best(self):
        return self.save['best']

    def bird_x(self):
        return int(min(self.disp.width / 6, MAX_BIRD_X))

    def speed_factor(self):
        return 1 + SPEED_BOOST * min(self.score, RAMP_SCORE) / RAMP_SCORE

    def current_gap(self):
        shrink = (PIPE_GAP_START - PIPE_GAP_MIN) * min(self.score, RAMP_SCORE) / RAMP_SCORE
        return int(round(PIPE_GAP_START - shrink))

    def ready_bird_y(self):
        return self.disp.ground_y * 0.5 - self.assets.skins[self.skin_index].height / 2

    def overlay(self, name, color, alpha):
        """A cached full-window colour overlay (flash, fade, pause dim)."""
        size = (self.disp.width, self.disp.height)
        key = (name, size)
        surf = self._overlays.get(key)
        if surf is None:
            surf = pygame.Surface(size)
            surf.fill(color)
            self._overlays = {k: v for k, v in self._overlays.items() if k[1] == size}
            self._overlays[key] = surf
        surf.set_alpha(int(clamp(alpha, 0, 255)))
        return surf

    # -- round state ----------------------------------------------------------
    def reset_round(self, first=False):
        self.state = 'ready'
        self.score = 0
        self.pipes = []
        self.particles.clear()
        self.combo.reset()
        self.ghost.reset()
        self.shake = 0.0
        self.flash = 0.0
        self.hitstop = 0.0
        self.grace = 0.0
        self.score_pop = 0.0
        self.die_sound = 0.0
        self.over_t = 0.0
        self.dying_t = 0.0
        self.landed = False
        self.new_best = False
        self.best_before = self.best
        self.paused = False
        self.moving_passed = 0                      # per-run achievement counters
        self.ceiling_bumps = 0
        self.muted_run = False
        self.menu_time = 0.0                        # time spent on the start screen this visit
        self.phen = None
        self.run_flaps = 0
        self.flap_times = []
        self.since_flap = 0.0
        self.airtime_done = False
        self.pause_time = 0.0
        self.close_streak = 0
        self.resume_cd = 0.0
        self.fade = 0.0 if first else 1.0
        self.night_start = random.random() < 0.3
        self.night_target = self.night_start
        if first:
            self.night_mix = 1.0 if self.night_target else 0.0
        self.bird = Bird(self.assets.skins[self.skin_index], self.bird_x(), self.ready_bird_y())

    def start_play(self):
        self.state = 'play'
        self.run_start = time.time()
        self.run_secs = 0.0
        self.run_unlocks = []
        self.last_run = None
        self.muted_run = self.audio.muted
        self.session_runs += 1
        self.stats['last_runs'] = self.stats.get('last_runs', 0) + 1
        hour = time.localtime().tm_hour
        period = ('morning' if 5 <= hour < 12 else 'afternoon' if 12 <= hour < 18
                  else 'evening' if 18 <= hour < 22 else 'night')
        periods = self.stats.setdefault('periods', [])
        if period not in periods:
            periods.append(period)
        self.emit('run_start', waited=self.menu_time, hour=hour, periods=len(periods),
                  session_runs=self.session_runs)
        first_x = self.bird.x + FIRST_PIPE_LEAD
        self.pipes = [self.make_pair(first_x, None)]
        self.feed_pipes()
        self.ghost.begin_run()                      # before the first flap: the recording starts at rest
        self.do_flap()

    def do_flap(self):
        self.bird.flap()
        self.audio.play('wing')
        if self.state == 'play':
            self.run_flaps += 1
            self.since_flap = 0.0
            self.flap_times = (self.flap_times + [self.world_t])[-10:]
            self.mark_last_second()
            self.emit('flap')
        cx, cy = self.bird.center
        for _ in range(3):
            self.particles.add(cx - 14 + random.uniform(-3, 3), cy + 6 + random.uniform(-3, 5),
                               random.uniform(-90, -30), random.uniform(30, 90), 0.35,
                               random.choice(((255, 255, 255), (233, 252, 217))), 4)

    def restart(self):
        self.audio.play('swoosh')
        quick = self.over_t < 1.0                   # pressed almost as soon as it was allowed
        self.session_restarts += 1
        self.restart_streak += 1
        self.quick_streak = self.quick_streak + 1 if quick else 0
        self.reset_round()
        self.emit('restart', streak=self.restart_streak, total=self.session_restarts,
                  quick=self.quick_streak)

    # -- pipes ------------------------------------------------------------------
    def pick_gap_top(self, previous, gap):
        play_h = self.disp.ground_y
        low = int(play_h * GAP_TOP_MIN_RATIO)
        high = play_h - gap - GAP_BOTTOM_MARGIN
        if previous is not None:
            narrowed_low = max(low, previous - MAX_GAP_SHIFT)
            narrowed_high = min(high, previous + MAX_GAP_SHIFT)
            if narrowed_low <= narrowed_high:
                low, high = narrowed_low, narrowed_high
        return random.randint(low, max(low, high))

    def make_pair(self, x, previous):
        gap = self.current_gap()
        top = self.pick_gap_top(previous.base_top if previous else None, gap)
        amplitude = 0.0
        if self.score >= MOVING_PIPES_FROM and random.random() < min(0.5, (self.score - 10) * 0.04):
            room = min(top - GAP_TOP_ABS_MIN, self.disp.ground_y - gap - GAP_BOTTOM_MARGIN - top)
            amplitude = clamp(room, 0, MOVING_PIPE_AMPLITUDE)
        color = 'red' if self.night_target else 'green'
        return PipePair(x, top, gap, color, amplitude)

    def feed_pipes(self):
        last = self.pipes[-1]
        while True:
            spacing = PIPE_SPACING * self.speed_factor()
            if last.x + spacing > self.disp.width + 40:
                break
            last = self.make_pair(last.x + spacing, last)
            self.pipes.append(last)

    # -- window handling --------------------------------------------------------
    def on_display_changed(self, old_w, old_h):
        d = self.disp
        self.backdrop.resize(d.width, d.height)
        self.pipe_art.ensure(d.height)
        if self.state == 'ready' or self.bird is None:
            return
        dh = d.height - old_h
        self.bird.y = max(0.0, self.bird.y + dh)
        self.bird.x = self.bird_x()
        self.particles.shift(dh)
        self.combo.shift(dh)
        self.ghost.shift(dh)
        for pair in self.pipes:
            high = max(GAP_TOP_ABS_MIN, d.ground_y - pair.gap - 12)
            pair.base_top = clamp(pair.base_top + dh, GAP_TOP_ABS_MIN, high)
        if self.state == 'play':
            self.grace = RESIZE_GRACE_SECONDS

    def apply_resize(self, width, height):
        self.on_display_changed(*self.disp.resize(width, height))
        if self.state == 'play':
            self.emit('window')

    def toggle_fullscreen(self):
        self.on_display_changed(*self.disp.toggle_fullscreen())
        self.emit('window')

    # -- input ------------------------------------------------------------------
    def process_events(self):
        focus_lost = getattr(pygame, 'WINDOWFOCUSLOST', None)
        for event in pygame.event.get():
            if event.type in (KEYDOWN, MOUSEBUTTONDOWN, MOUSEMOTION):
                self.last_input = self.ui_t
            if event.type == QUIT:
                self.quit()
            elif event.type == VIDEORESIZE:
                self.apply_resize(event.w, event.h)
            elif focus_lost is not None and event.type == focus_lost:
                if self.state == 'play' and not self.paused:
                    self.paused = True
            elif event.type == KEYDOWN:
                self.on_key(event.key, event.unicode)
            elif event.type == MOUSEBUTTONDOWN and event.button == 1:
                self.mouse_down = True
                self.on_click(event.pos)
            elif event.type == MOUSEBUTTONDOWN and self.view in ('achievements', 'history') \
                    and event.button in (4, 5):                                          # mouse wheel
                step = -ACH_STEP if event.button == 4 else ACH_STEP
                if self.view == 'history':
                    self.scroll_history(step)
                else:
                    self.scroll_achievements(step)
            elif event.type == MOUSEMOTION and self.mouse_down:
                if self.ach_drag:
                    self.ach_scroll = self.ach_drag[1] - (event.pos[1] - self.ach_drag[0])
                if self.hist_drag:
                    self.hist_scroll = self.hist_drag[1] - (event.pos[1] - self.hist_drag[0])
                x, y = event.pos
                if not (0 <= x < self.disp.width and 0 <= y < self.disp.height):
                    self.emit('window_leave')               # dragged out of the window
            elif event.type == MOUSEBUTTONUP and event.button == 1:
                self.mouse_down = False
                self.ach_drag = None
                self.hist_drag = None
        # Size changes that did not arrive as an event (e.g. maximise).
        current = pygame.display.get_surface().get_size()
        if current != (self.disp.width, self.disp.height):
            self.apply_resize(*current)

    def on_key(self, key, text=''):
        if key == K_F11:
            self.toggle_fullscreen()
        elif key == K_F3:
            self.show_fps = not self.show_fps
            if self.show_fps:
                self.emit('fps')
        elif self.view == 'secret':
            self.on_key_secret(key, text)
        elif key == K_m:
            self.toggle_mute()
        elif self.view == 'achievements':
            self.on_key_achievements(key)
        elif self.view == 'history':
            self.on_key_history(key)
        elif self.view == 'settings':
            self.on_key_settings(key)
        elif self.state == 'ready' and self.view == 'game' and self.menu_key(key):
            pass
        elif key in (K_p, K_ESCAPE):
            self.toggle_pause()
        elif key in (K_SPACE, K_UP, K_w):
            self.on_action(flap=True)
        elif key in (K_RETURN, K_KP_ENTER):
            self.on_action(flap=False)
        elif self.state == 'ready' and key == K_a:
            self.open_achievements()
        elif self.state == 'ready' and key == K_h:
            self.open_history()
        elif self.state == 'ready' and key == K_s:
            self.open_settings()
        elif self.state == 'ready' and key in (K_c, K_RIGHT):
            self.change_skin(+1)
        elif self.state == 'ready' and key == K_LEFT:
            self.change_skin(-1)

    def on_click(self, pos):
        pause_rect, mute_rect = self.icon_rects()
        if mute_rect.collidepoint(pos):
            self.toggle_mute()
        elif self.view == 'achievements':
            self.click_achievements(pos)
        elif self.view == 'history':
            self.click_history(pos)
        elif self.view == 'settings':
            self.click_settings(pos)
        elif self.view == 'secret':
            pass
        elif self.state == 'ready' and self.show_fps and self.fps_rect().collidepoint(pos):
            self.dev_note()
        elif self.state == 'ready' and pause_rect.collidepoint(pos):    # the trophy icon
            self.open_achievements()
        elif self.state == 'ready' and self.history_rect().collidepoint(pos):    # the clock icon
            self.open_history()
        elif self.state == 'ready' and self.settings_rect().collidepoint(pos):   # the sliders icon
            self.open_settings()
        elif self.state == 'ready' and self.menu_zone(pos):
            self.on_menu_click(self.menu_zone(pos))
        elif self.state == 'play' and pause_rect.collidepoint(pos):
            self.toggle_pause()
        elif self.state == 'over':
            if pos[1] >= self.disp.ground_y:
                self.count_ground_click()
            if self.button_active() and self.over_layout()['button'].collidepoint(pos):
                self.restart()
        else:
            if self.state == 'ready' and pos[1] >= self.disp.ground_y:
                self.count_ground_click()
            self.on_action(flap=True)

    # -- hidden menu interactions ---------------------------------------------------
    def fps_rect(self):
        return pygame.Rect(0, self.disp.height - 34, 110, 34)

    def dev_note(self):
        self.emit('dev_note')
        self.open_page('dev', 'game')

    def count_ground_click(self):
        self.stats['ground_clicks'] = self.stats.get('ground_clicks', 0) + 1
        self.emit('ground_click', total=self.stats['ground_clicks'])

    def menu_zone(self, pos):
        """Name of the hidden hotspot under pos on the start screen (or None)."""
        d = self.disp
        zones = (('door', pygame.Rect(d.width - 92, d.ground_y - 112, 44, 70)),      # invisible
                 ('corner_bl', pygame.Rect(0, d.height - 48, 48, 48)),
                 ('corner_br', pygame.Rect(d.width - 48, d.height - 48, 48, 48)),
                 ('bird', self.bird.rect.inflate(10, 10)),
                 ('title', self.title_rect))
        for name, rect in zones:
            if rect.collidepoint(pos):
                return name
        return None

    def on_menu_click(self, zone):
        now = self.ui_t
        log = self.tap_log.setdefault(zone, [])
        log.append(now)
        del log[:-3]
        taps = 1
        if len(log) >= 2 and log[-1] - log[-2] <= DOOR_TAP_WINDOW:
            taps = 3 if len(log) == 3 and log[-2] - log[-3] <= DOOR_TAP_WINDOW else 2
        if zone == 'bird':
            self.logo_clicks += 1
        elif zone == 'title':
            self.title_clicks += 1
        if now - self.last_zone_click > 3.0:
            self.click_seq = []
        self.last_zone_click = now
        self.click_seq = (self.click_seq + [zone])[-4:]
        self.audio.play({'bird': 'wing', 'title': 'point', 'door': 'hit'}.get(zone, 'swoosh'))
        self.emit('menu_click', zone=zone, taps=taps)
        if self.click_seq == ['corner_bl', 'corner_br', 'corner_br', 'corner_bl']:
            self.click_seq = []
            self.emit('menu_seq')
        if zone == 'door' and taps >= 3:
            self.open_secret()

    def menu_key(self, key):
        """Hidden shortcuts on the start screen. Returns True if the key was used."""
        self.key_seq = (self.key_seq + [key])[-3:]
        if self.key_seq == [K_f, K_l, K_y]:
            self.key_seq = []
            self.emit('konami')
            self.start_phenomenon('glitch', force=True, count=False)
        if key == K_d:                                  # the hidden dark mode
            self.dark_mode = not self.dark_mode
            self.audio.play('swoosh')
            self.emit('shortcut')
            return True
        return False

    # -- the Other Side ----------------------------------------------------------------
    def open_secret(self):
        self.view = 'secret'
        self.sec = {'mode': 'terminal', 'page': None, 'back': 'game'}
        self.term_lines = ['WELCOME TO THE OTHER SIDE.', 'TYPE A WORD. PRESS ENTER.']
        self.term_buffer = ''
        self.audio.play('swoosh')
        self.emit('secret_open')

    def open_page(self, name, back):
        self.view = 'secret'
        self.sec = {'mode': 'page', 'page': name, 'back': back}
        self.audio.play(PAGE_SOUNDS.get(name, 'secret'))
        self.emit('secret_page', page=name)

    def on_key_secret(self, key, text):
        sec = self.sec
        if key == K_ESCAPE:
            if sec['mode'] == 'page' and sec['back'] == 'terminal':
                self.sec = {'mode': 'terminal', 'page': None, 'back': 'game'}
            else:
                self.view = 'game'
                self.audio.play('swoosh')
        elif sec['mode'] == 'terminal':
            if key in (K_RETURN, K_KP_ENTER):
                self.submit_code()
            elif key == K_BACKSPACE:
                self.term_buffer = self.term_buffer[:-1]
            elif text and len(text) == 1 and text.isascii() and text.isalnum() and len(self.term_buffer) < 12:
                self.term_buffer += text.upper()

    def submit_code(self):
        word, self.term_buffer = self.term_buffer.strip().upper(), ''
        if not word:
            return
        self.term_lines.append('> ' + word)
        self.term_lines.extend(self.run_code(word))
        del self.term_lines[:-40]

    def run_code(self, word):
        """Handle one typed word; returns the terminal's reply lines."""
        if word in SIMPLE_CODES:
            self.audio.play('secret')
            self.emit('code_ok', code=word)
            return SIMPLE_CODES[word]
        if word in PAGE_CODES:
            self.open_page(PAGE_CODES[word], 'terminal')
            return ['OPENING...']
        if word in OK_PAGE_CODES:
            self.emit('code_ok', code=word)
            self.open_page(OK_PAGE_CODES[word], 'terminal')
            return ['OPENING...']
        if word in ('RAVEN', 'GHOST'):
            self.unlock_skin(word.lower() if word == 'GHOST' else 'black')
            return ['A NEW BIRD JOINS YOU.', 'PRESS C ON THE MENU.']
        if word == 'MIRROR':
            self.mirror = not self.mirror
            return ['THE WORLD FLIPS.' if self.mirror else 'THE WORLD RETURNS.']
        if word == 'OPEN':
            if not self.achievements.has('the_creator'):
                return ['THE DOOR IS LOCKED.']
            self.emit('code_ok', code=word)
            self.open_page('door', 'terminal')
            return ['OPENING...']
        if word == 'LIE':
            if not self.achievements.has('last_secret'):
                return ['NOT YET.']
            self.emit('code_ok', code=word)
            self.open_page('lie', 'terminal')
            return ['LOOK AGAIN.']
        if word == 'AGAIN':
            self.emit('code_ok', code=word)
            self.begin_again()
            return []
        if word == 'HELP':
            return ['ANY WORD CAN BE A KEY.', 'ESC LEAVES THIS PLACE.']
        if word == 'EXIT':
            self.view = 'game'
            return []
        self.stats['wrong_codes'] = self.stats.get('wrong_codes', 0) + 1
        self.emit('code_wrong', n=self.stats['wrong_codes'])
        return ['ACCESS DENIED.']

    def begin_again(self):
        """Back to the very start, as if the game had just been opened."""
        self.view = 'game'
        self.dark_mode = self.mirror = False
        self.restart_streak = self.quick_streak = 0
        self.reset_round()
        self.audio.play('swoosh')

    def skin_ok(self, index):
        base = len(Assets.SKINS)
        return index < base or HIDDEN_SKINS[index - base] in self.save['secrets']

    def unlock_skin(self, which):
        secrets = self.save['secrets']
        if which not in secrets:
            secrets.append(which)
            self.audio.play('skin_unlock')
        self.skin_index = len(Assets.SKINS) + HIDDEN_SKINS.index(which)
        self.skins_seen.add(self.skin_index)
        self.bird.skin = self.assets.skins[self.skin_index]
        self.save.set(skin=self.skin_index, skins_seen=sorted(self.skins_seen), secrets=secrets)
        self.emit('skin_unlock', which=which)

    def on_action(self, flap):
        if self.paused:
            self.toggle_pause()
        elif self.state == 'ready':
            self.start_play()
        elif self.state == 'play':
            if flap:
                self.do_flap()
        elif self.state == 'over' and self.over_t >= GAME_OVER_INPUT_DELAY:
            self.restart()

    def toggle_pause(self):
        if self.paused:
            self.paused = False
            self.pause_time = 0.0
            self.resume_cd = 1.5                    # 3-2-1 before the game carries on
        elif self.state == 'play' and self.resume_cd <= 0:
            self.paused = True

    def toggle_mute(self):
        self.audio.muted = not self.audio.muted
        self.save.set(muted=self.audio.muted)
        self.muted_run = self.muted_run and self.audio.muted

    def change_skin(self, step):
        for _ in range(len(self.assets.skins)):
            self.skin_index = (self.skin_index + step) % len(self.assets.skins)
            if self.skin_ok(self.skin_index):
                break
        self.bird.skin = self.assets.skins[self.skin_index]
        self.skins_seen.add(self.skin_index)
        self.restart_streak = self.quick_streak = 0
        self.save.set(skin=self.skin_index, skins_seen=sorted(self.skins_seen))
        self.audio.play('swoosh')
        base = len(Assets.SKINS)                    # hidden birds do not count for "Fashionista"
        self.emit('skin', seen=len([i for i in self.skins_seen if i < base]), total=base)

    # -- achievements page: input -------------------------------------------------
    def open_achievements(self):
        self.view = 'achievements'
        self.restart_streak = self.quick_streak = 0
        self.ach_scroll = 0.0
        self.ach_drag = None
        self.audio.play('swoosh')

    def close_achievements(self):
        self.view = 'game'
        self.ach_drag = None
        self.audio.play('swoosh')

    def scroll_achievements(self, dy):
        self.ach_scroll = clamp(self.ach_scroll + dy, 0, self.ach_layout()['max_scroll'])

    def on_key_achievements(self, key):
        page = self.ach_layout()['view'].height - 20
        if key in (K_ESCAPE, K_BACKSPACE, K_a):
            self.close_achievements()
        elif key == K_UP:
            self.scroll_achievements(-ACH_STEP)
        elif key == K_DOWN:
            self.scroll_achievements(ACH_STEP)
        elif key == K_PAGEUP:
            self.scroll_achievements(-page)
        elif key == K_PAGEDOWN:
            self.scroll_achievements(page)
        elif key == K_HOME:
            self.ach_scroll = 0.0
        elif key == K_END:
            self.ach_scroll = self.ach_layout()['max_scroll']

    def click_achievements(self, pos):
        if self.icon_rects()[0].collidepoint(pos):          # the back icon
            self.close_achievements()
        elif self.ach_layout()['view'].collidepoint(pos):
            self.ach_drag = (pos[1], self.ach_scroll)

    # -- session history ----------------------------------------------------------
    def note_unlock(self, achievement):
        """Remember what the current run earned. (Unlocks on the menu belong to no run.)"""
        if self.state in ('dying', 'over') and self.last_run is not None:
            self.last_run['ach'].append(achievement.key)      # earned right after the crash
            self.save.set()
        elif self.state in ('play', 'dying'):
            self.run_unlocks.append(achievement.key)

    def record_run(self):
        """Write this run to the history (called once, when the bird dies)."""
        number = self.stats.get('history_runs', 0) + 1
        self.stats['history_runs'] = number
        entry = {'n': number, 'start': round(self.run_start, 1), 'secs': round(self.run_secs, 1),
                 'score': self.score, 'ach': list(self.run_unlocks), 'best': bool(self.new_best)}
        self.run_unlocks = []
        self.history.insert(0, entry)
        del self.history[HISTORY_MAX:]
        self.save.data['history'] = self.history              # written by the save in kill()
        self.last_run = entry

    def history_rect(self):
        return pygame.Rect(44, 10, 28, 28)

    def open_history(self):
        self.view = 'history'
        self.restart_streak = self.quick_streak = 0
        self.hist_items = build_history_items(self.history)
        self.hist_scroll = 0.0
        self.hist_drag = None
        self.audio.play('swoosh')
        self.emit('history')

    def close_history(self):
        self.view = 'game'
        self.hist_drag = None
        self.audio.play('swoosh')

    def hist_max_scroll(self):
        return max(0, self.hist_items[1] - self.ach_layout()['view'].height)

    def scroll_history(self, dy):
        self.hist_scroll = clamp(self.hist_scroll + dy, 0, self.hist_max_scroll())

    def on_key_history(self, key):
        page = self.ach_layout()['view'].height - 20
        if key in (K_ESCAPE, K_BACKSPACE, K_h):
            self.close_history()
        elif key == K_UP:
            self.scroll_history(-ACH_STEP)
        elif key == K_DOWN:
            self.scroll_history(ACH_STEP)
        elif key == K_PAGEUP:
            self.scroll_history(-page)
        elif key == K_PAGEDOWN:
            self.scroll_history(page)
        elif key == K_HOME:
            self.hist_scroll = 0.0
        elif key == K_END:
            self.hist_scroll = self.hist_max_scroll()

    def click_history(self, pos):
        if self.icon_rects()[0].collidepoint(pos):          # the back icon
            self.close_history()
        elif self.ach_layout()['view'].collidepoint(pos):
            self.hist_drag = (pos[1], self.hist_scroll)

    # -- settings (ghost replay) ----------------------------------------------------
    def settings_rect(self):
        return pygame.Rect(78, 10, 28, 28)

    def open_settings(self):
        self.view = 'settings'
        self.restart_streak = self.quick_streak = 0
        self.set_sel = 0
        self.audio.play('swoosh')

    def close_settings(self):
        self.view = 'game'
        self.audio.play('swoosh')

    def settings_layout(self):
        d = self.disp
        width = min(d.width - 32, 520)
        x = (d.width - width) // 2
        rows, y = [], 164
        for key, label in GHOST_ROWS:
            rows.append((key, label, pygame.Rect(x, y, width, 36)))
            y += 42
        return {'head': pygame.Rect(x, 74, width, 28), 'preview': pygame.Rect(x, 108, width, 50), 'rows': rows}

    @staticmethod
    def settings_controls(key, rect):
        """Clickable parts of a settings row: {name: rect}."""
        cy = rect.centery - 13
        if key == 'opacity':
            plus = pygame.Rect(rect.right - 38, cy, 26, 26)
            return {'plus': plus, 'minus': pygame.Rect(plus.x - 72, cy, 26, 26)}
        if key == 'color':
            return {'color%d' % i: pygame.Rect(rect.right - 12 - 26 * (4 - i) - 6 * (3 - i), cy, 26, 26)
                    for i in range(4)}
        return {'toggle': pygame.Rect(rect.right - 76, cy, 64, 26)}

    def settings_change(self, key, step=1, index=None):
        s = self.ghost.settings
        if key == 'opacity':
            i = clamp(GHOST_OPACITY_STEPS.index(s.values['opacity']) + step, 0, len(GHOST_OPACITY_STEPS) - 1)
            s.set('opacity', GHOST_OPACITY_STEPS[i])
        elif key == 'color':
            names = [name for name, _ in GHOST_COLORS]
            i = index if index is not None else (names.index(s.values['color']) + step) % len(names)
            s.set('color', names[i])
        else:
            s.set(key, not s.values[key])
        self.audio.play('swoosh')

    def on_key_settings(self, key):
        rows = [k for k, _ in GHOST_ROWS]
        current = rows[self.set_sel]
        if key in (K_ESCAPE, K_BACKSPACE, K_s):
            self.close_settings()
        elif key == K_UP:
            self.set_sel = (self.set_sel - 1) % len(rows)
        elif key == K_DOWN:
            self.set_sel = (self.set_sel + 1) % len(rows)
        elif key == K_LEFT:
            self.settings_change(current, -1)
        elif key in (K_RIGHT, K_RETURN, K_KP_ENTER, K_SPACE):
            self.settings_change(current, +1)

    def click_settings(self, pos):
        if self.icon_rects()[0].collidepoint(pos):                  # the back icon
            self.close_settings()
            return
        for i, (key, _, rect) in enumerate(self.settings_layout()['rows']):
            if not rect.collidepoint(pos):
                continue
            self.set_sel = i
            for name, part in self.settings_controls(key, rect).items():
                if part.collidepoint(pos):
                    if name == 'plus':
                        self.settings_change(key, +1)
                    elif name == 'minus':
                        self.settings_change(key, -1)
                    elif name.startswith('color'):
                        self.settings_change(key, index=int(name[5:]))
                    else:
                        self.settings_change(key)
                    return
            if key not in ('opacity', 'color'):                     # a click anywhere on a switch row
                self.settings_change(key)
            return

    def draw_settings(self, surface):
        d, f = self.disp, self.font
        lay = self.settings_layout()
        s = self.ghost.settings
        surface.blit(self.overlay('dim', (0, 0, 0), 110), (0, 0))
        title = self.fit_text('SETTINGS', d.width - 96, 4, gradient=((255, 226, 92), (244, 128, 36)),
                              outline=DARK, shadow=(60, 40, 52))
        surface.blit(title, title.get_rect(center=(d.width // 2, 40)))

        best = self.ghost.best
        self.draw_header_bar(surface, lay['head'], 'GHOST REPLAY', 'BEST %d' % best.score if best else 'EMPTY')

        # live preview: the real bird and its ghost, drawn with the current options
        card = lay['preview']
        pygame.draw.rect(surface, DARK, card, border_radius=7)
        pygame.draw.rect(surface, SAND, card.inflate(-4, -4), border_radius=6)
        skin = self.assets.skins[self.skin_index]
        mid = card.centery
        you_x, ghost_x = card.centerx - 70, card.centerx + 50
        real = skin.frames[1]
        surface.blit(real, real.get_rect(center=(you_x, mid)))
        ghost = self.ghost.renderer.image(skin, 1, 0, s.rgb, s.alpha if s.enabled else 0, s.glow)
        if ghost is not None:
            surface.blit(ghost, ghost.get_rect(center=(ghost_x, mid - 3)))
        if s.enabled and s.trail:
            for i in range(5):
                dot = self.ghost.renderer.dot(s.rgb, 4 if i < 2 else 2, min(3, i))
                surface.blit(dot, (ghost_x - 26 - i * 12, mid - 3 + (2 if i % 2 else -2)))
        for text, x in (('YOU', you_x), ('GHOST', ghost_x)):
            label = f.render(text, 1, (226, 92, 34))
            surface.blit(label, label.get_rect(midbottom=(x, card.bottom - 3)))

        mouse = pygame.mouse.get_pos()
        for i, (key, label, rect) in enumerate(lay['rows']):
            selected = i == self.set_sel
            pygame.draw.rect(surface, ORANGE if selected else DARK, rect, border_radius=7)
            pygame.draw.rect(surface, (240, 228, 150) if selected else SAND, rect.inflate(-4, -4), border_radius=6)
            name = f.render(label, 2, WHITE, outline=DARK)
            surface.blit(name, name.get_rect(midleft=(rect.x + 14, rect.centery)))
            parts = self.settings_controls(key, rect)
            if key == 'opacity':
                for sign, part in (('-', parts['minus']), ('+', parts['plus'])):
                    hot = part.collidepoint(mouse)
                    pygame.draw.rect(surface, DARK, part, border_radius=6)
                    pygame.draw.rect(surface, (255, 236, 160) if hot else (198, 189, 120), part.inflate(-4, -4), border_radius=5)
                    mark = f.render(sign, 2, DARK)
                    surface.blit(mark, mark.get_rect(center=part.center))
                value = f.render('%d' % s.values['opacity'], 2, WHITE, outline=DARK)
                surface.blit(value, value.get_rect(center=((parts['minus'].right + parts['plus'].x) // 2, rect.centery)))
            elif key == 'color':
                for index, (cname, rgb) in enumerate(GHOST_COLORS):
                    part = parts['color%d' % index]
                    chosen = cname == s.values['color']
                    pygame.draw.rect(surface, WHITE if chosen else DARK, part, border_radius=6)
                    pygame.draw.rect(surface, rgb, part.inflate(-6, -6) if chosen else part.inflate(-4, -4), border_radius=4)
            else:
                part, on = parts['toggle'], s.values[key]
                pygame.draw.rect(surface, DARK, part, border_radius=13)
                pygame.draw.rect(surface, (110, 200, 90) if on else (150, 138, 142), part.inflate(-4, -4), border_radius=11)
                knob_x = part.right - 15 if on else part.x + 15
                pygame.draw.circle(surface, WHITE, (knob_x, part.centery), 8)
                pygame.draw.circle(surface, DARK, (knob_x, part.centery), 8, 2)
                text = f.render('ON' if on else 'OFF', 2, WHITE, outline=DARK)
                where = (text.get_rect(midleft=(part.x + 8, part.centery)) if on
                         else text.get_rect(midright=(part.right - 8, part.centery)))
                surface.blit(text, where)
        hint = f.render('ARROWS TO CHANGE - ESC TO GO BACK', 1, (255, 236, 160), outline=DARK)
        surface.blit(hint, hint.get_rect(center=(d.width // 2, d.ground_y - 20)))

    # -- simulation -------------------------------------------------------------
    def scroll_world(self, dx):
        self.ground_offset = (self.ground_offset + dx) % self.assets.ground_w
        self.bg_offset += dx * BG_PARALLAX
        self.backdrop.advance(dx)

    def update(self, dt):
        self.ui_t += dt
        self.update_toast(dt)
        if self.state == 'ready':
            self.menu_time += dt
            self.emit('menu_wait', idle=self.ui_t - self.last_input, menu_time=self.menu_time)
        if self.fade > 0:
            self.fade = max(0.0, self.fade - dt / 0.35)
        if self.paused:
            if self.state == 'play':
                self.pause_time += dt
                self.emit('paused', secs=self.pause_time)
            return
        if self.resume_cd > 0:
            self.resume_cd -= dt
            return
        if self.hitstop > 0:                         # a brief freeze sells the impact
            self.hitstop -= dt
            return

        self.world_t += dt
        if self.phen is not None:
            self.phen['t'] += dt
            if self.phen['t'] >= self.phen['dur']:
                self.phen = None
        if self.state == 'play':
            self.run_secs += dt
        if self.state in ('play', 'dying'):
            self.stats['play_seconds'] = self.stats.get('play_seconds', 0.0) + dt
            self.emit('play_time', secs=self.stats['play_seconds'])
        self.shake = max(0.0, self.shake - dt / 0.45)
        self.flash = max(0.0, self.flash - dt / 0.28)
        self.score_pop = max(0.0, self.score_pop - dt)
        if self.grace > 0:
            self.grace -= dt
        if self.die_sound > 0:
            self.die_sound -= dt
            if self.die_sound <= 0:
                self.audio.play('die')

        target = 1.0 if self.night_target else 0.0
        step = dt / NIGHT_FADE_SECONDS
        self.night_mix += clamp(target - self.night_mix, -step, step)

        if self.state == 'ready':
            self.update_ready(dt)
        elif self.state == 'play':
            self.update_play(dt)
        elif self.state == 'dying':
            self.update_dying(dt)
        elif self.state == 'over':
            before = self.over_t
            self.over_t += dt
            self.update_over_sounds(before)
        self.particles.update(dt, self.disp.ground_y + 2)
        self.combo.update(dt)
        self.ghost.update(dt)

    def update_ready(self, dt):
        self.scroll_world(SCROLL_SPEED * dt)
        bird = self.bird
        bird.x = self.bird_x()
        bird.y = self.ready_bird_y() + 6 * math.sin(self.world_t * 4.0)
        bird.angle = 2.0 * math.sin(self.world_t * 4.0)
        bird.animate(dt)

    def update_play(self, dt):
        bird = self.bird
        speed = SCROLL_SPEED * self.speed_factor()
        steps = max(1, math.ceil(dt / PHYSICS_STEP))
        h = dt / steps
        used = 0.0                                   # gameplay time spent so far inside this frame
        for _ in range(steps):
            used += h
            self.ghost.sub = used
            if bird.step(h):
                self.ceiling_bumps += 1
                self.emit('ceiling', bumps=self.ceiling_bumps)
            for pair in self.pipes:
                pair.advance(speed * h, h)
            self.scroll_world(speed * h)
            self.check_scoring()
            if self.grace <= 0:
                hit = self.find_collision()
                if hit:
                    self.ghost.advance(used)         # record the crash moment itself
                    self.kill(hit)
                    return
            self.track_close_calls()
        bird.animate(dt)
        bird.update_angle(dt)
        self.ghost.advance(dt)
        if self.phen is None and random.randrange(ULTRA_RARE_ODDS) == 0:
            self.start_phenomenon('jackpot')
        self.since_flap += dt
        if not self.airtime_done and self.since_flap >= 0.8:
            self.airtime_done = True
            self.emit('airtime')
        # Drop pipes that left the screen, but always keep the newest one: it is
        # the anchor the next pipe is spaced from (spacing can exceed the window
        # width on narrow windows at high speed).
        newest = self.pipes[-1]
        self.pipes = [p for p in self.pipes if p is newest or p.x + self.assets.pipe_w > -10]
        self.feed_pipes()

    def check_scoring(self):
        bird_mid = self.bird.x + self.bird.skin.width / 2
        for pair in self.pipes:
            if not pair.scored and pair.x + self.assets.pipe_w / 2 < bird_mid:
                pair.scored = True
                self.score += 1
                self.save.data['pipes_total'] += 1          # written to disk when the run ends
                if pair.amplitude:
                    self.moving_passed += 1
                self.score_pop = 0.2
                self.audio.play('point')
                tier = self.combo.on_pass(pair, self.bird)
                self.ghost.on_pass()
                if self.score % MILESTONE_EVERY == 0:
                    if tier is None:                       # a combo tier cue already celebrates this one
                        self.audio.play('milestone')
                        self.milestone_sparkles()
                elif self.score == MOVING_PIPES_FROM:      # pipes start to bob from here
                    self.audio.play('power_up')
                was_night = self.night_target
                self.night_target = self.night_start ^ ((self.score // NIGHT_EVERY) % 2 == 1)
                if self.night_target != was_night:
                    self.audio.play('night')               # sky switches, either way
                if self.night_target and not was_night:
                    self.emit('night')
                self.emit('score', score=self.score, moving_passed=self.moving_passed,
                          pipes_total=self.save['pipes_total'])
                self.roll_phenomenon()

    def milestone_sparkles(self):
        """A tiny burst around the bird: 8 square particles, practically free."""
        cx, cy = self.bird.center
        for i in range(8):
            ang = i * math.tau / 8 + random.uniform(-0.2, 0.2)
            speed = random.uniform(90, 170)
            self.particles.add(cx, cy, math.cos(ang) * speed, math.sin(ang) * speed, 0.45,
                               random.choice(((255, 255, 255), (255, 238, 130))), 6, drag=3.0)

    def track_close_calls(self):
        """Measure the clearance while the bird is inside a pipe's column and
        report it once the bird has cleared the pipe untouched."""
        bird = self.bird
        rect = bird.rect
        top_edge = rect.y + bird.opaque_top
        bottom_edge = rect.y + bird.opaque_bottom
        pipe_w = self.assets.pipe_w
        for pair in self.pipes:
            if pair.x > rect.right:
                break
            if pair.checked:
                continue
            if pair.x + pipe_w < rect.left:
                pair.checked = True
                if pair.clean:
                    if pair.min_margin <= CLOSE_STREAK_PX:
                        self.close_streak += 1
                        self.emit('close_streak', n=self.close_streak)
                    else:
                        self.close_streak = 0
                    if pair.min_margin <= CLOSE_CALL_PX:
                        self.emit('close_call', margin=pair.min_margin)
                    if pair.saved:
                        self.emit('last_second')
                continue
            margin = min(top_edge - pair.gap_top, pair.gap_top + pair.gap - bottom_edge)
            if margin < 0:
                # The sprite's box pokes into the pipe, which only counts as a
                # real overlap if the pixels touch (possible during the resize grace).
                if self.grace > 0 and pair.collides(bird, self.pipe_art):
                    pair.clean = False
                margin = 0
            pair.min_margin = min(pair.min_margin, margin)

    def mark_last_second(self):
        """A tap while the bird's feet are within LAST_SECOND_PX of the lower pipe."""
        bird = self.bird
        rect = bird.rect
        bottom_edge = rect.y + bird.opaque_bottom
        for pair in self.pipes:
            if pair.x > rect.right:
                break
            if pair.x + self.assets.pipe_w < rect.left:
                continue
            if 0 <= pair.gap_top + pair.gap - bottom_edge <= LAST_SECOND_PX:
                pair.saved = True

    def find_collision(self):
        bird = self.bird
        if bird.y + bird.opaque_bottom >= self.disp.ground_y:
            return 'ground'
        rect = bird.rect
        pipe_w = self.assets.pipe_w
        for pair in self.pipes:
            if pair.x > rect.right:
                break
            if pair.x + pipe_w < rect.left:
                continue
            if pair.collides(bird, self.pipe_art):
                return 'pipe'
        return None

    def kill(self, reason):
        bird = self.bird
        bird.dead = True
        self.state = 'dying'
        self.dying_t = 0.0
        self.hitstop = 0.07
        self.flash = 1.0
        self.shake = 1.0
        self.audio.play('hit')
        self.die_sound = 0.2
        if reason == 'ground':
            bird.y = self.disp.ground_y - bird.skin.bottoms[1]
            bird.vy = 0
        else:
            bird.vy = -220.0                         # a small knock before the fall
        cx, cy = bird.center
        colours = (bird.skin.feather, bird.skin.feather, (255, 255, 255))
        for _ in range(16):
            ang = random.uniform(0, math.tau)
            speed = random.uniform(120, 380)
            self.particles.add(cx, cy, math.cos(ang) * speed, math.sin(ang) * speed - 120,
                               random.uniform(0.8, 1.4), random.choice(colours),
                               random.uniform(8, 13), gravity=700, drag=1.3,
                               spin=random.uniform(-10, 10), feather=True)
        self.combo.on_death()
        if self.score > self.best:
            self.new_best = True
            self.save.set(best=self.score)
        self.ghost.on_run_end(self.new_best)         # saves the flight only when it is a new best
        self.stats['losses'] = self.stats.get('losses', 0) + 1
        self.session_scores.append(self.score)
        if self.session_runs == 1:                   # first run of this session: "The Ritual"
            first = self.stats.setdefault('first_scores', [])
            first.append(self.score)
            del first[:-5]
            self.emit('ritual', scores=list(first))
        self.emit('death', score=self.score, reason=reason, flaps=self.run_flaps,
                  scores=list(self.session_scores))
        self.record_run()
        self.save.set()                              # also stores the lifetime counters

    def update_dying(self, dt):
        bird = self.bird
        self.dying_t += dt
        if not self.landed:
            steps = max(1, math.ceil(dt / PHYSICS_STEP))
            for _ in range(steps):
                bird.step(dt / steps)
            bird.update_angle(dt)
            image = bird.image()
            bottom = bird.center[1] + image.get_height() / 2
            if bottom >= self.disp.ground_y:
                bird.angle = -90.0
                image = bird.image()
                bird.y = self.disp.ground_y - image.get_height() / 2 - bird.skin.height / 2
                bird.vy = 0
                self.landed = True
                self.land_effects()
        if (self.landed and self.dying_t > 0.35) or self.dying_t > 2.0:
            self.state = 'over'
            self.over_t = 0.0
            self.audio.play('swoosh')

    def update_over_sounds(self, before):
        """Medal and NEW BEST cues, timed to the score panel animation (see draw_over)."""
        done = self.over_timeline()[2]
        kind = medal_for(self.score)
        if kind and before < done <= self.over_t:
            self.audio.play('medal_' + kind)
        if self.new_best:
            moment = done + (NEW_BEST_DELAY if kind else 0.0)
            if before < moment <= self.over_t:
                self.audio.play('new_best')

    def land_effects(self):
        cx = self.bird.center[0]
        ground = self.disp.ground_y
        self.shake = max(self.shake, 0.4)
        for _ in range(10):
            self.particles.add(cx + random.uniform(-8, 8), ground - 2,
                               random.uniform(-200, 200), -random.uniform(60, 240),
                               random.uniform(0.4, 0.7),
                               random.choice((SAND, (240, 236, 190), (196, 186, 118))),
                               random.choice((4, 6)), gravity=900)

    # -- drawing ----------------------------------------------------------------
    def draw(self):
        screen = self.disp.surface
        if self.shake > 0.05:
            if self.canvas is None or self.canvas.get_size() != screen.get_size():
                self.canvas = pygame.Surface(screen.get_size()).convert()
            self.draw_world(self.canvas)
            amp = int(9 * self.shake)
            screen.blit(self.canvas, (random.randint(-amp, amp), random.randint(-amp, amp)))
        else:
            self.draw_world(screen)
        self.combo.draw_flash(screen)

        if self.state in ('play', 'dying'):
            self.draw_hud(screen)
        elif self.state == 'ready':
            if self.view == 'achievements':
                self.draw_achievements(screen)
            elif self.view == 'history':
                self.draw_history(screen)
            elif self.view == 'settings':
                self.draw_settings(screen)
            elif self.view == 'secret':
                self.draw_secret(screen)
            else:
                self.draw_ready(screen)
        elif self.state == 'over':
            self.draw_over(screen)
        if self.state != 'ready':
            self.combo.draw_fx(screen)
            self.ghost.draw_notice(screen)
        self.draw_icons(screen)
        if self.paused:
            self.draw_pause(screen)
        elif self.resume_cd > 0:
            self.draw_countdown(screen)
        if self.mirror and self.view == 'game':                # the secret parallel world
            screen.blit(pygame.transform.flip(screen, True, False), (0, 0))
        self.draw_phen('screen', screen)
        self.draw_toast(screen)
        if self.flash > 0:
            screen.blit(self.overlay('flash', WHITE, 190 * self.flash), (0, 0))
        if self.fade > 0:
            screen.blit(self.overlay('fade', (0, 0, 0), 255 * self.fade), (0, 0))
        if self.show_fps:
            text = self.font.render(f'FPS {self.clock.get_fps():.0f}', 2, WHITE, outline=DARK)
            screen.blit(text, (8, self.disp.height - text.get_height() - 6))

    def draw_world(self, surface):
        self.backdrop.draw(surface, self.night_mix, self.bg_offset, self.world_t)
        self.draw_phen('back', surface)
        for pair in self.pipes:
            pair.draw(surface, self.pipe_art)
        tile, tile_w = self.assets.ground, self.assets.ground_w
        x = -int(self.ground_offset)
        while x < self.disp.width:
            surface.blit(tile, (x, self.disp.ground_y))
            x += tile_w
        self.draw_phen('front', surface)
        if self.bird and self.view not in ('achievements', 'history', 'settings'):
            self.ghost.draw(surface)                 # under the real bird, never on top of it
            self.bird.draw(surface)
        self.particles.draw(surface)
        if self.dark_mode and self.view == 'game':
            self.draw_darkness(surface)

    def draw_digits(self, surface, value, center_x, y, scale=1.0, center_y=False):
        images = [self.assets.numbers[int(ch)] for ch in str(value)]
        if scale != 1.0:
            images = [pygame.transform.scale(i, (max(1, int(i.get_width() * scale)),
                                                 max(1, int(i.get_height() * scale)))) for i in images]
        gap = 2
        total = sum(i.get_width() for i in images) + gap * (len(images) - 1)
        tallest = max(i.get_height() for i in images)
        top = y - tallest // 2 if center_y else y
        x = center_x - total // 2
        for image in images:
            surface.blit(image, (x, top))
            x += image.get_width() + gap

    def draw_hud(self, surface):
        if self.phen and self.phen['kind'] == 'strange':       # the score turns into a question
            mark = self.font.render('?', 6, WHITE, outline=DARK)
            surface.blit(mark, mark.get_rect(center=(self.disp.width // 2, 50)))
            return
        pop = self.score_pop / 0.2
        self.draw_digits(surface, self.score, self.disp.width // 2, 50, scale=1 + 0.3 * pop)
        self.combo.draw_hud(surface)

    def draw_ready(self, surface):
        d, f = self.disp, self.font
        play_h = d.ground_y
        cx, t = d.width // 2, self.ui_t

        title = f.render('HAPPY BIRD', 5, gradient=((255, 226, 92), (244, 128, 36)),
                        outline=DARK, shadow=(60, 40, 52))
        bob = int(3 * math.sin(t * 2.4))
        self.title_rect = title.get_rect(center=(cx, int(play_h * 0.15) + bob))
        surface.blit(title, self.title_rect)

        label = f.render('BEST', 2, WHITE, outline=DARK)
        label_y = int(play_h * 0.15) + 58
        surface.blit(label, label.get_rect(center=(cx, label_y)))
        self.draw_digits(surface, self.best, cx, label_y + 38, 0.75 + 0.06 * math.sin(t * 3), center_y=True)

        banner = self.assets.get_ready
        surface.blit(banner, banner.get_rect(center=(cx, int(play_h * 0.58) + int(4 * math.sin(t * 3)))))

        if int(t * 1.6) % 2 == 0:
            hint = f.render('PRESS SPACE TO FLAP', 2, WHITE, outline=DARK)
            surface.blit(hint, hint.get_rect(center=(cx, play_h - 46)))
        keys = f.render('C BIRD   M MUTE   P PAUSE', 2, (255, 236, 160), outline=DARK)
        surface.blit(keys, keys.get_rect(center=(cx, play_h - 22)))

    # -- game over screen -------------------------------------------------------
    def over_layout(self):
        d, a = self.disp, self.assets
        title_h = a.game_over.get_height()
        btn_w, btn_h = a.button.get_size()
        extra = COMBO_CARD_H + 10 if self.combo.enabled else 0       # room for the combo statistics
        block = title_h + 14 + PANEL_H + extra + 20 + btn_h
        top = max(18, (d.ground_y - block) // 2 - 6)
        cx = d.width // 2
        panel_y = top + title_h + 14
        return {
            'title_y': top + title_h // 2,
            'panel': pygame.Rect(cx - PANEL_W // 2, panel_y, PANEL_W, PANEL_H),
            'card': pygame.Rect(cx - PANEL_W // 2, panel_y + PANEL_H + 10, PANEL_W, COMBO_CARD_H),
            'button': pygame.Rect(0, 0, btn_w, btn_h).move(cx - btn_w // 2, panel_y + PANEL_H + extra + 20),
        }

    def over_timeline(self):
        count_start = 0.75
        count_dur = clamp(self.score * 0.035, 0.25, 1.0) if self.score else 0.0
        done = count_start + count_dur
        return count_start, count_dur, done, done + 0.15

    def button_active(self):
        return self.over_t >= self.over_timeline()[3] + 0.1

    def draw_over(self, surface):
        d, a, f = self.disp, self.assets, self.font
        lay = self.over_layout()
        t, score = self.over_t, self.score
        count_start, count_dur, done, btn_t = self.over_timeline()
        cx = d.width // 2

        ty = lerp(-60, lay['title_y'], ease_out_back(clamp(t / 0.4, 0, 1)))
        surface.blit(a.game_over, a.game_over.get_rect(center=(cx, round(ty))))

        pe = ease_out_cubic(clamp((t - 0.30) / 0.45, 0, 1))
        if pe > 0:
            panel = self.panel_base.copy()
            progress = 1.0 if count_dur == 0 else clamp((t - count_start) / count_dur, 0, 1)
            shown = int(score * progress)
            counting_done = t >= done
            best_shown = self.best if counting_done else self.best_before

            def put(img, **anchor):
                panel.blit(img, img.get_rect(**anchor))

            put(f.render('MEDAL', 2, ORANGE), center=(44, 22))
            put(f.render('SCORE', 2, ORANGE), topright=(PANEL_W - 18, 14))
            put(f.render(shown, 3, WHITE, outline=DARK), topright=(PANEL_W - 14, 30))
            put(f.render('BEST', 2, ORANGE), topright=(PANEL_W - 18, 62))
            best_img = f.render(best_shown, 3, WHITE, outline=DARK)
            put(best_img, topright=(PANEL_W - 14, 78))
            if self.new_best and counting_done and int((t - done) * 2.5) % 2 == 0:
                badge = f.render('NEW', 2, WHITE, outline=(200, 40, 40))
                put(badge, topright=(PANEL_W - 14 - best_img.get_width() - 4, 82))

            kind = medal_for(score)
            if kind and counting_done:
                s = ease_out_back(clamp((t - done) / 0.35, 0, 1))
                medal = self.medal_images[kind]
                size = max(2, int(medal.get_width() * s))
                put(pygame.transform.scale(medal, (size, size)), center=(44, 62))
                if t - done > 0.35 and int(t * 1.4) % 3 == 0:        # twinkle on the rim
                    spark = (30, 49)
                    panel.fill(WHITE, (spark[0] - 1, spark[1] - 5, 2, 10))
                    panel.fill(WHITE, (spark[0] - 5, spark[1] - 1, 10, 2))

            y = lay['panel'].y + (1 - pe) * (d.height - lay['panel'].y)
            surface.blit(panel, (lay['panel'].x, round(y)))

        self.combo.draw_summary(surface, lay['card'], t, 0.55)

        be = clamp((t - btn_t) / 0.25, 0, 1)
        if be > 0:
            rect = lay['button']
            image = a.button
            if self.button_active() and rect.collidepoint(pygame.mouse.get_pos()):
                image = a.button_down if self.mouse_down else a.button_hover
            image.set_alpha(int(255 * be))
            center = (rect.centerx, rect.centery + round((1 - ease_out_cubic(be)) * 18))
            surface.blit(image, image.get_rect(center=center))
            image.set_alpha(255)

    # -- overlays -----------------------------------------------------------------
    def icon_rects(self):
        w = self.disp.width
        return pygame.Rect(10, 10, 28, 28), pygame.Rect(w - 38, 10, 28, 28)

    def draw_icons(self, surface):
        if self._icon_bg is None:
            self._icon_bg = pygame.Surface((28, 28), pygame.SRCALPHA)
            pygame.draw.rect(self._icon_bg, (0, 0, 0, 90), (0, 0, 28, 28), border_radius=6)
        pause_rect, mute_rect = self.icon_rects()
        mouse = pygame.mouse.get_pos()

        def button(rect, draw_glyph):
            surface.blit(self._icon_bg, rect)
            glyph = pygame.Surface((28, 28), pygame.SRCALPHA)
            color = WHITE if rect.collidepoint(mouse) else (225, 225, 225)
            draw_glyph(glyph, color)
            surface.blit(glyph, rect)

        def pause_glyph(g, color):
            pygame.draw.rect(g, color, (8, 7, 4, 14))
            pygame.draw.rect(g, color, (16, 7, 4, 14))

        def mute_glyph(g, color):
            pygame.draw.polygon(g, color, [(6, 11), (10, 11), (15, 7), (15, 21), (10, 17), (6, 17)])
            if self.audio.muted:
                pygame.draw.line(g, (255, 110, 110), (18, 10), (24, 18), 2)
                pygame.draw.line(g, (255, 110, 110), (18, 18), (24, 10), 2)
            else:
                pygame.draw.lines(g, color, False, [(18, 10), (20, 12), (20, 16), (18, 18)], 2)
                pygame.draw.lines(g, color, False, [(21, 7), (24, 10), (24, 18), (21, 21)], 2)

        def trophy_glyph(g, color):
            gold = (255, 226, 100) if color == WHITE else (240, 192, 52)
            pygame.draw.rect(g, gold, (5, 7, 5, 7), 2)
            pygame.draw.rect(g, gold, (18, 7, 5, 7), 2)
            pygame.draw.polygon(g, gold, [(9, 5), (19, 5), (19, 12), (16, 16), (12, 16), (9, 12)])
            pygame.draw.rect(g, gold, (13, 16, 2, 4))
            pygame.draw.rect(g, gold, (9, 20, 10, 3))

        def back_glyph(g, color):
            pygame.draw.lines(g, color, False, [(17, 7), (10, 14), (17, 21)], 3)

        def history_glyph(g, color):
            tint = (176, 234, 255) if color == WHITE else (122, 202, 238)
            pygame.draw.circle(g, tint, (14, 14), 9, 2)
            pygame.draw.lines(g, tint, False, [(14, 8), (14, 14), (18, 16)], 2)

        def tip(rect, text):                            # small label under a hovered icon
            if rect.collidepoint(mouse):
                label = self.font.render(text, 1, WHITE, outline=DARK)
                surface.blit(label, (rect.x, rect.bottom + 4))

        def settings_glyph(g, color):                   # three sliders
            for y, knob in ((9, 11), (14, 18), (19, 13)):
                pygame.draw.line(g, color, (6, y), (22, y), 2)
                pygame.draw.circle(g, color, (knob, y), 3)

        if self.view in ('achievements', 'history', 'settings'):
            button(pause_rect, back_glyph)
        elif self.view == 'secret':
            pass
        elif self.state == 'ready':
            button(pause_rect, trophy_glyph)
            button(self.history_rect(), history_glyph)
            button(self.settings_rect(), settings_glyph)
            tip(pause_rect, 'ACHIEVEMENTS - A')
            tip(self.history_rect(), 'HISTORY - H')
            tip(self.settings_rect(), 'SETTINGS - S')
        elif self.state == 'play' and not self.paused:
            button(pause_rect, pause_glyph)
        button(mute_rect, mute_glyph)

    def draw_darkness(self, surface):
        """The hidden dark mode: night everywhere except a pool of light around the bird."""
        w, h = surface.get_size()
        if self._dark is None or self._dark.get_size() != (w, h):
            self._dark = pygame.Surface((w, h), pygame.SRCALPHA)
        if self._glow is None:
            self._glow = pygame.Surface((280, 280), pygame.SRCALPHA)
            for r in range(140, 0, -1):
                k = 1 - r / 140                                    # smoothstep: soft at both ends
                pygame.draw.circle(self._glow, (0, 0, 0, int(232 * k * k * (3 - 2 * k))), (140, 140), r)
        self._dark.fill((4, 6, 18, 232))
        cx, cy = (self.bird.center if self.bird else (w / 2, h / 2))
        self._dark.blit(self._glow, (int(cx) - 140, int(cy) - 140), special_flags=BLEND_RGBA_SUB)
        surface.blit(self._dark, (0, 0))

    def draw_secret(self, surface):
        d, sec = self.disp, self.sec
        w, h = d.width, d.height
        green, dim = (110, 255, 160), (70, 150, 100)
        surface.fill((6, 10, 14))
        for y in range(0, h, 4):                                 # scanlines
            surface.fill((11, 17, 23), (0, y, w, 1))
        if sec['mode'] == 'page':
            title, lines = PAGES[sec['page']]
            head = self.fit_text(title, w - 40, 3, fill=green, outline=(10, 40, 30))
            surface.blit(head, head.get_rect(center=(w // 2, 76)))
            for i, line in enumerate(lines):
                img = self.fit_text(line, w - 40, 2, fill=green)
                surface.blit(img, img.get_rect(center=(w // 2, 150 + i * 28)))
            foot = self.font.render('ESC TO RETURN', 2, dim)
        else:
            head = self.fit_text('THE OTHER SIDE', w - 40, 3, fill=green, outline=(10, 40, 30))
            surface.blit(head, head.get_rect(center=(w // 2, 56)))
            room = max(1, (h - 190) // 20)
            for i, line in enumerate(self.term_lines[-room:]):
                img = self.fit_text(line, w - 40, 2, fill=green if line.startswith('>') else dim)
                surface.blit(img, (20, 100 + i * 20))
            cursor = '_' if int(self.ui_t * 2) % 2 == 0 else ' '
            prompt = self.fit_text('> ' + self.term_buffer + cursor, w - 40, 2, fill=WHITE)
            surface.blit(prompt, (20, h - 74))
            foot = self.font.render('ENTER SEND   ESC LEAVE', 2, dim)
        surface.blit(foot, foot.get_rect(center=(w // 2, h - 30)))

    # -- hidden phenomena -----------------------------------------------------------
    def start_phenomenon(self, kind, force=False, count=True):
        """Begin a hidden event. count=False shows the effect without crediting it."""
        if self.phen is not None and not force:
            return
        self.phen = {'kind': kind, 't': 0.0, 'dur': PHENOMENA[kind][0], 'seed': random.random()}
        if kind == 'jackpot':
            self.audio.play('jackpot')
        if count:
            seen = self.save['seen']
            if kind not in seen:
                seen.append(kind)
                self.save.set()
            self.emit('phenomenon', kind=kind, seen=set(seen))

    def roll_phenomenon(self):
        if self.phen is not None or random.random() >= PHENOMENON_CHANCE:
            return
        seen = self.save['seen']
        kinds = [k for k, (_, weight, _) in PHENOMENA.items() if weight]
        weights = [PHENOMENA[k][1] * (1 if k in seen else 3) for k in kinds]   # favour new ones
        self.start_phenomenon(random.choices(kinds, weights)[0])

    def draw_phen(self, layer, surface):
        ph = self.phen
        if ph is None or PHENOMENA[ph['kind']][2] != layer:
            return
        getattr(self, 'fx_' + ph['kind'])(surface, ph['t'], ph['dur'], ph['seed'])

    @staticmethod
    def _env(t, dur, fade=0.4):
        return clamp(min(t / fade, (dur - t) / fade), 0.0, 1.0)

    def fx_glitch(self, surface, t, dur, seed):
        rng = random.Random(int(t * 24) + int(seed * 1000))
        w, h = surface.get_size()
        for _ in range(7):
            y, hh, dx = rng.randrange(0, max(1, h - 40)), rng.randint(6, 32), rng.randint(-48, 48)
            surface.blit(surface.subsurface((0, y, w, hh)).copy(), (dx, y))
            if rng.random() < 0.4:
                bar = pygame.Surface((w, hh // 2 + 1))
                bar.fill(rng.choice(((255, 0, 80), (0, 255, 200), (255, 255, 0))))
                bar.set_alpha(70)
                surface.blit(bar, (0, y))

    def fx_distort(self, surface, t, dur, seed):
        env = math.sin(math.pi * clamp(t / dur, 0, 1))
        source = surface.copy()
        w, h = surface.get_size()
        for y in range(0, h, 4):
            dx = int(math.sin(y * 0.045 + t * 9) * 12 * env)
            if dx:
                surface.blit(source, (dx, y), (0, y, w, 4))

    def fx_static(self, surface, t, dur, seed):
        rng = random.Random(int(t * 30))
        w, h = surface.get_size()
        surface.blit(self.overlay('dim', (0, 0, 0), 150), (0, 0))
        for _ in range(min(2500, w * h // 160)):
            v = rng.randrange(60, 255)
            surface.fill((v, v, v), (rng.randrange(0, w, 4), rng.randrange(0, h, 4), 4, 4))
        if int(t * 6) % 2 == 0:
            text = self.fit_text('NO SIGNAL', w - 40, 4, fill=WHITE, outline=DARK)
            surface.blit(text, text.get_rect(center=(w // 2, h // 2)))

    def fx_mystery(self, surface, t, dur, seed):
        rng = random.Random(int(seed * 1e6))
        w, h = surface.get_size()
        mark = self.font.render('?', 3, (255, 236, 160), outline=DARK)
        mark.set_alpha(int(255 * self._env(t, dur)))
        for _ in range(18):
            x, speed, y0 = rng.randrange(0, max(1, w - 24)), rng.uniform(80, 200), rng.uniform(-200, 0)
            surface.blit(mark, (x, (y0 + speed * t) % (h + 40) - 20))
        mark.set_alpha(255)

    def fx_warning(self, surface, t, dur, seed):
        w, h = surface.get_size()
        pulse = 0.5 + 0.5 * math.sin(t * 14)
        surface.blit(self.overlay('warn', (200, 0, 0), 40 + 70 * pulse), (0, 0))
        if int(t * 5) % 2 == 0:
            big = self.fit_text('WARNING', w - 40, 6, fill=(255, 70, 60), outline=DARK, shadow=(60, 40, 52))
            surface.blit(big, big.get_rect(center=(w // 2, h // 2 - 20)))
            small = self.fit_text('YOU HAVE BEEN WARNED', w - 40, 2, fill=WHITE, outline=DARK)
            surface.blit(small, small.get_rect(center=(w // 2, h // 2 + 30)))

    def fx_signal(self, surface, t, dur, seed):
        # S O S in blinks: dot = 0.18 s, dash = 0.54 s
        beats, at = [], 0.2
        for length in (1, 1, 1, 3, 3, 3, 1, 1, 1):
            beats.append((at, at + 0.18 * length))
            at += 0.18 * length + 0.18
        lit = any(a <= t < b for a, b in beats)
        cx, cy = surface.get_width() - 24, 56
        if lit:
            for radius, alpha in ((16, 40), (11, 90), (6, 255)):
                glow = pygame.Surface((radius * 2, radius * 2), pygame.SRCALPHA)
                pygame.draw.circle(glow, (255, 240, 150, alpha), (radius, radius), radius)
                surface.blit(glow, (cx - radius, cy - radius))
        else:
            pygame.draw.circle(surface, (90, 80, 60), (cx, cy), 3)

    def fx_jackpot(self, surface, t, dur, seed):
        hue = (t * 360) % 360
        color = pygame.Color(0)
        color.hsva = (hue, 80, 100, 100)
        surface.blit(self.overlay('jackpot', (color.r, color.g, color.b), 90 * self._env(t, dur, 0.3)), (0, 0))
        text = self.fit_text('1 IN A MILLION!', surface.get_width() - 30, 4,
                             gradient=((255, 240, 120), (255, 120, 60)), outline=DARK, shadow=(60, 40, 52))
        surface.blit(text, text.get_rect(center=(surface.get_width() // 2, surface.get_height() // 3)))

    def fx_disappear(self, surface, t, dur, seed):
        w = surface.get_width()
        pop = dur * 0.7
        x, y = int(w * 0.7 + 10 * math.sin(t * 2)), int(self.disp.ground_y - 90 - 60 * t)
        if t < pop:
            pygame.draw.line(surface, DARK, (x, y + 16), (x - 3, y + 44), 2)
            pygame.draw.ellipse(surface, DARK, (x - 14, y - 16, 28, 34))
            pygame.draw.ellipse(surface, (232, 72, 72), (x - 12, y - 14, 24, 30))
            pygame.draw.ellipse(surface, (255, 190, 190), (x - 8, y - 10, 6, 9))
        elif t < pop + 0.25:                                    # a few shards, then nothing
            k = (t - pop) / 0.25
            for i in range(8):
                a = i * math.tau / 8
                pygame.draw.rect(surface, (232, 72, 72), (x + math.cos(a) * 26 * k, y + math.sin(a) * 26 * k, 4, 4))

    def fx_ufo(self, surface, t, dur, seed):
        w = surface.get_width()
        x = int(w + 40 - (w + 100) * t / dur)
        y = int(74 + 12 * math.sin(t * 3))
        pygame.draw.ellipse(surface, (120, 232, 240), (x - 10, y - 12, 20, 18))
        pygame.draw.ellipse(surface, DARK, (x - 24, y - 2, 48, 18))
        pygame.draw.ellipse(surface, (170, 178, 190), (x - 22, y, 44, 13))
        for i in range(-2, 3):
            lamp = (255, 230, 90) if (int(t * 6) + i) % 2 else (255, 120, 80)
            surface.fill(lamp, (x + i * 8 - 1, y + 5, 3, 3))

    def fx_watcher(self, surface, t, dur, seed):
        env = self._env(t, dur, 0.6)
        x, y = int(self.disp.width * (0.2 + 0.5 * seed)), self.disp.ground_y - 150
        eyes = pygame.Surface((70, 34), pygame.SRCALPHA)
        closed = (t * 1.5) % 1.0 > 0.88
        look = 0
        if self.bird:
            look = 1 if self.bird.x > x else -1
        for cx in (18, 52):
            if closed:
                pygame.draw.line(eyes, (230, 230, 230), (cx - 9, 17), (cx + 9, 17), 3)
            else:
                pygame.draw.ellipse(eyes, (235, 235, 235), (cx - 10, 4, 20, 26))
                pygame.draw.ellipse(eyes, (20, 20, 30), (cx - 4 + look * 3, 11, 8, 12))
        eyes.set_alpha(int(220 * env))
        surface.blit(eyes, (x - 35, y))

    def fx_orb(self, surface, t, dur, seed):
        if self._orb_glow is None:
            glow = pygame.Surface((96, 96))
            for r in range(48, 0, -1):
                pygame.draw.circle(glow, lerp_color((0, 0, 0), (255, 214, 110), (1 - r / 48) ** 2), (48, 48), r)
            self._orb_glow = glow
        size = max(2, int(96 * (0.5 + 0.5 * self._env(t, dur, 0.8))))
        glow = pygame.transform.smoothscale(self._orb_glow, (size, size))
        cx = int(self.disp.width * 0.3 + 30 * math.sin(t * 0.9))
        cy = int(130 + 10 * math.sin(t * 1.7))
        surface.blit(glow, (cx - size // 2, cy - size // 2), special_flags=BLEND_RGB_ADD)
        pygame.draw.circle(surface, (255, 250, 210), (cx, cy), 4)

    def fx_curtain(self, surface, t, dur, seed):
        """A castle hides behind the skyline and fades in and out."""
        base = self.disp.ground_y - 40
        art = pygame.Surface((220, 190), pygame.SRCALPHA)
        stone = (38, 66, 88, 255)
        pygame.draw.rect(art, stone, (30, 100, 160, 90))
        for x, top in ((18, 60), (172, 60), (90, 20)):
            pygame.draw.rect(art, stone, (x, top, 32, 190 - top))
            for i in range(4):
                pygame.draw.rect(art, stone, (x + i * 9, top - 7, 5, 8))
        for i in range(8):
            pygame.draw.rect(art, stone, (36 + i * 20, 92, 10, 9))
        for wx, wy in ((102, 50), (30, 90), (184, 90), (96, 130), (122, 130)):
            if (int(t * 3) + wx) % 5:
                art.fill((255, 214, 110, 255), (wx, wy, 5, 8))
        art.set_alpha(int(190 * self._env(t, dur, 0.8)))
        surface.blit(art, (int(self.disp.width * 0.5 - 110), base - 190))

    def fx_phantom(self, surface, t, dur, seed):
        bird = self.bird
        if bird is None:
            return
        skin = bird.skin
        frames = self._phantoms.get(skin.name)
        if frames is None:
            frames = []
            for frame in skin.frames:
                dark = frame.copy()
                dark.fill((50, 50, 70, 255), special_flags=BLEND_RGBA_MULT)
                frames.append(dark)
            self._phantoms[skin.name] = frames
        image = pygame.transform.rotate(frames[bird.frame], -bird.angle)
        image.set_alpha(int(150 * self._env(t, dur, 0.6)))
        cx = self.disp.width - bird.center[0]
        cy = self.disp.ground_y - bird.center[1]
        surface.blit(image, image.get_rect(center=(round(cx), round(cy))))

    def fx_warnsign(self, surface, t, dur, seed):
        env = self._env(t, dur, 0.5)
        x, ground = int(self.disp.width * 0.78), self.disp.ground_y
        sign = pygame.Surface((60, 96), pygame.SRCALPHA)
        pygame.draw.rect(sign, DARK, (28, 40, 4, 56))
        pygame.draw.polygon(sign, DARK, [(30, 0), (59, 46), (1, 46)])
        pygame.draw.polygon(sign, (255, 214, 60), [(30, 8), (51, 42), (9, 42)])
        mark = self.font.render('!', 3, DARK)
        sign.blit(mark, mark.get_rect(center=(30, 30)))
        sign.set_alpha(int(255 * env))
        surface.blit(sign, (x - 30, ground - 92))

    def fx_visitor(self, surface, t, dur, seed):
        x = int(self.disp.width + 20 - 72 * t)
        y = self.disp.ground_y - 22
        step = int(t * 5) % 2
        pygame.draw.rect(surface, (30, 28, 42), (x - 6, y - 2, 12, 16))             # robe
        pygame.draw.rect(surface, (30, 28, 42), (x - 5, y - 10, 10, 9))             # hood
        surface.fill((255, 255, 255), (x - 3, y - 6, 2, 2))
        surface.fill((255, 255, 255), (x + 1, y - 6, 2, 2))
        surface.fill((30, 28, 42), (x - 5 + step * 3, y + 14, 3, 6))
        surface.fill((30, 28, 42), (x + 2 - step * 3, y + 14, 3, 6))

    # -- achievements page and unlock banner --------------------------------------
    def fit_text(self, text, max_width, max_scale=2, **style):
        """Render text at the largest scale (down to 1) that fits max_width."""
        image = None
        for scale in range(max_scale, 0, -1):
            image = self.font.render(text, scale, **style)
            if image.get_width() <= max_width:
                return image
        if image.get_width() > max_width:
            image = image.subsurface((0, 0, max(1, int(max_width)), image.get_height()))
        return image

    def ach_layout(self):
        d = self.disp
        row_w = min(d.width - 32, 660)
        view = pygame.Rect((d.width - row_w) // 2, 112, row_w, max(60, d.ground_y - 40 - 112))
        return {'view': view, 'content_h': ACH_CONTENT_H,
                'max_scroll': max(0, ACH_CONTENT_H - view.height)}

    def draw_achievements(self, surface):
        d, f = self.disp, self.font
        lay = self.ach_layout()
        view = lay['view']
        self.ach_scroll = clamp(self.ach_scroll, 0, lay['max_scroll'])
        surface.blit(self.overlay('dim', (0, 0, 0), 110), (0, 0))

        title = self.fit_text('ACHIEVEMENTS', d.width - 96, 4, gradient=((255, 226, 92), (244, 128, 36)),
                              outline=DARK, shadow=(60, 40, 52))
        surface.blit(title, title.get_rect(center=(d.width // 2, 44)))
        counter = f.render(f'{self.achievements.count} / {len(ACHIEVEMENTS)} UNLOCKED', 2, WHITE, outline=DARK)
        surface.blit(counter, counter.get_rect(center=(d.width // 2, 86)))

        # One size for every hint line: big when the longest still fits, else small.
        line_scale = 2 if (ACH_WIDEST * 6 - 1) * 2 <= view.width - 72 else 1
        scroll = int(self.ach_scroll)
        surface.set_clip(view.inflate(0, 4))
        for kind, obj, offset, height in ACH_ITEMS:
            y = view.y + offset - scroll
            if y + height < view.y or y > view.bottom:
                continue
            rect = pygame.Rect(view.x, y, view.width, height)
            if kind == 'head':
                self.draw_group_header(surface, rect, *obj)
            else:
                self.draw_achievement_row(surface, rect, obj, line_scale)
        surface.set_clip(None)

        if lay['max_scroll'] > 0:                                   # scrollbar
            track = pygame.Rect(view.right + 6, view.y, 4, view.height)
            pygame.draw.rect(surface, DARK, track, border_radius=2)
            thumb_h = max(24, int(view.height * view.height / lay['content_h']))
            thumb_y = view.y + int((view.height - thumb_h) * self.ach_scroll / lay['max_scroll'])
            pygame.draw.rect(surface, SAND, (track.x, thumb_y, 4, thumb_h), border_radius=2)

        hint = f.render('ESC TO GO BACK', 2, (255, 236, 160), outline=DARK)
        surface.blit(hint, hint.get_rect(center=(d.width // 2, d.ground_y - 20)))

    def draw_group_header(self, surface, rect, code, title):
        items = ACH_BY_GROUP[code]
        done = sum(1 for a in items if self.achievements.is_unlocked(a))
        self.draw_header_bar(surface, rect, title, f'{done}/{len(items)}')

    def draw_header_bar(self, surface, rect, title, right_text):
        pygame.draw.rect(surface, DARK, rect, border_radius=6)
        pygame.draw.rect(surface, (120, 96, 110), rect.inflate(-4, -4), border_radius=5)
        count = self.font.render(right_text, 2, (255, 226, 92), outline=DARK)
        surface.blit(count, count.get_rect(midright=(rect.right - 12, rect.centery)))
        name = self.fit_text(title, rect.width - count.get_width() - 40, 2, fill=WHITE, outline=DARK)
        surface.blit(name, name.get_rect(midleft=(rect.x + 14, rect.centery)))

    # -- session history page -------------------------------------------------------
    def draw_history(self, surface):
        d, f = self.disp, self.font
        view = self.ach_layout()['view']
        items, content_h = self.hist_items
        max_scroll = max(0, content_h - view.height)
        self.hist_scroll = clamp(self.hist_scroll, 0, max_scroll)
        surface.blit(self.overlay('dim', (0, 0, 0), 110), (0, 0))

        title = self.fit_text('SESSION HISTORY', d.width - 96, 4, gradient=((255, 226, 92), (244, 128, 36)),
                              outline=DARK, shadow=(60, 40, 52))
        surface.blit(title, title.get_rect(center=(d.width // 2, 44)))
        runs = len(self.history)
        text = 'NO RUNS LOGGED' if not runs else f'{runs} RUN{"" if runs == 1 else "S"} LOGGED'
        counter = f.render(text, 2, WHITE, outline=DARK)
        surface.blit(counter, counter.get_rect(center=(d.width // 2, 86)))

        if not items:
            line1 = self.fit_text('NO FLIGHTS YET', view.width, 3, fill=WHITE, outline=DARK)
            line2 = self.fit_text('FINISH A RUN TO SEE IT HERE', view.width, 2, fill=(255, 236, 160), outline=DARK)
            surface.blit(line1, line1.get_rect(center=(d.width // 2, view.centery - 14)))
            surface.blit(line2, line2.get_rect(center=(d.width // 2, view.centery + 22)))
        scroll = int(self.hist_scroll)
        surface.set_clip(view.inflate(0, 4))
        for kind, obj, offset, height in items:
            y = view.y + offset - scroll
            if y + height < view.y or y > view.bottom:
                continue
            rect = pygame.Rect(view.x, y, view.width, height)
            if kind == 'sum':
                self.draw_history_summary(surface, rect)
            elif kind == 'head':
                day, count = obj
                self.draw_header_bar(surface, rect, day_title(day), f'{count} RUN{"" if count == 1 else "S"}')
            else:
                self.draw_history_card(surface, rect, obj)
        surface.set_clip(None)

        if max_scroll > 0:                                          # scrollbar
            track = pygame.Rect(view.right + 6, view.y, 4, view.height)
            pygame.draw.rect(surface, DARK, track, border_radius=2)
            thumb_h = max(24, int(view.height * view.height / content_h))
            thumb_y = view.y + int((view.height - thumb_h) * self.hist_scroll / max_scroll)
            pygame.draw.rect(surface, SAND, (track.x, thumb_y, 4, thumb_h), border_radius=2)

        hint = f.render('ESC TO GO BACK', 2, (255, 236, 160), outline=DARK)
        surface.blit(hint, hint.get_rect(center=(d.width // 2, d.ground_y - 20)))

    def draw_history_summary(self, surface, rect):
        f, history = self.font, self.history
        pygame.draw.rect(surface, DARK, rect, border_radius=8)
        pygame.draw.rect(surface, (120, 96, 110), rect.inflate(-4, -4), border_radius=7)
        stats = (('RUNS', str(len(history))),
                 ('BEST', str(max(e['score'] for e in history))),
                 ('TIME', fmt_duration(sum(e['secs'] for e in history))))
        col_w = (rect.width - 16) // 3
        for i, (label, value) in enumerate(stats):
            cx = rect.x + 8 + col_w * i + col_w // 2
            name = f.render(label, 2, (255, 236, 160), outline=DARK)
            surface.blit(name, name.get_rect(center=(cx, rect.y + 20)))
            number = self.fit_text(value, col_w - 12, 3, fill=WHITE, outline=DARK)
            surface.blit(number, number.get_rect(center=(cx, rect.y + 46)))
            if i:
                pygame.draw.rect(surface, DARK, (rect.x + 8 + col_w * i - 1, rect.y + 14, 2, 46))

        # Recent scores, oldest to newest, coloured like the medals they earned.
        caption = f.render('RECENT RUNS', 1, (255, 226, 92))
        surface.blit(caption, (rect.x + 14, rect.y + 70))
        scores = [e['score'] for e in history[:HIST_BARS]][::-1]
        top, chart_h = max(max(scores), 1), 22
        base = rect.y + 106
        slot = (rect.width - 28) / HIST_BARS
        for i, score in enumerate(scores):
            h = max(2, int(chart_h * score / top))
            kind = medal_for(score)
            color = MEDAL_PALETTES[kind]['base'] if kind else SAND
            x = rect.x + 14 + int(i * slot)
            surface.fill(color, (x, base - h, max(2, int(slot) - 2), h))
        pygame.draw.rect(surface, DARK, (rect.x + 14, base, rect.width - 28, 2))

    def draw_stat(self, surface, x, y, label, value, room):
        """'LABEL value' on one line: big when it fits, small otherwise."""
        for scale in (2, 1):
            name = self.font.render(label, scale, (226, 92, 34))
            number = self.font.render(value, scale, DARK)
            if name.get_width() + 6 + number.get_width() <= room:
                break
        dy = 0 if scale == 2 else 4
        surface.blit(name, (x, y + dy))
        surface.blit(number, (x + name.get_width() + 6, y + dy))

    def draw_history_card(self, surface, rect, e):
        f = self.font
        pygame.draw.rect(surface, DARK, rect, border_radius=7)
        pygame.draw.rect(surface, (240, 224, 128) if e['best'] else SAND, rect.inflate(-4, -4), border_radius=6)
        kind = medal_for(e['score'])
        icon = self.medal_images[kind] if kind else self.empty_medal
        surface.blit(icon, icon.get_rect(center=(rect.x + 31, rect.y + 35)))

        text_x = rect.x + 62
        score_w = 76
        room = rect.right - 14 - score_w - text_x
        run = f.render('RUN %d' % e['n'], 2, WHITE, outline=DARK)
        surface.blit(run, (text_x, rect.y + 5))
        if e['best']:
            badge = f.render('NEW BEST', 1, WHITE, outline=(200, 40, 40))
            if run.get_width() + 8 + badge.get_width() <= room:
                surface.blit(badge, badge.get_rect(midleft=(text_x + run.get_width() + 8, rect.y + 5 + run.get_height() // 2)))
        self.draw_stat(surface, text_x, rect.y + 28, 'START', fmt_clock(e['start']), room)
        self.draw_stat(surface, text_x, rect.y + 47, 'TIME', fmt_duration(e['secs']), room)

        label = f.render('SCORE', 2, (226, 92, 34))
        surface.blit(label, label.get_rect(topright=(rect.right - 16, rect.y + 10)))
        score = self.fit_text(e['score'], score_w, 3, fill=WHITE, outline=DARK)
        surface.blit(score, score.get_rect(topright=(rect.right - 14, rect.y + 30)))

        lines = history_ach_lines(e)
        if not lines:
            return
        top = rect.y + HIST_TOP_H
        pygame.draw.rect(surface, (176, 168, 120), (rect.x + 12, top - 2, rect.width - 24, 2))
        caption = f.render('UNLOCKED', 1, (226, 92, 34))
        surface.blit(caption, (rect.x + 14, top + 6))
        for i, line in enumerate(lines):
            cy = top + HIST_CAP_H + i * HIST_ACH_H + HIST_ACH_H // 2
            if isinstance(line, int):
                more = self.font.render('+%d MORE' % line, 2, (104, 78, 92))
                surface.blit(more, more.get_rect(midleft=(rect.x + 14, cy)))
                continue
            small = self.small_medals[line.tier]
            surface.blit(small, small.get_rect(center=(rect.x + 25, cy)))
            name = self.fit_text(line.name, rect.right - 14 - (rect.x + 44), 2, fill=WHITE, outline=DARK)
            surface.blit(name, name.get_rect(midleft=(rect.x + 44, cy)))

    def draw_achievement_row(self, surface, rect, achievement, line_scale):
        unlocked = self.achievements.is_unlocked(achievement)
        pygame.draw.rect(surface, DARK, rect, border_radius=6)
        fill = SAND if unlocked else (170, 162, 118)
        pygame.draw.rect(surface, fill, rect.inflate(-4, -4), border_radius=5)
        icon = self.medal_images[achievement.tier] if unlocked else self.locked_icon
        surface.blit(icon, icon.get_rect(center=(rect.x + 31, rect.centery)))

        text_x = rect.x + 62
        room = rect.right - text_x - 10
        if unlocked:
            name = self.fit_text(achievement.name, room, 2, fill=WHITE, outline=DARK)
            line = self.fit_text(achievement.desc, room, line_scale, fill=DARK)
        else:
            name = self.fit_text('???', room, 2, fill=(255, 236, 160), outline=DARK)
            line = self.fit_text(achievement.hint, room, line_scale, fill=(104, 78, 92))
        surface.blit(name, (text_x, rect.y + 8))
        surface.blit(line, (text_x, rect.y + 37 - line.get_height() // 2))

    @staticmethod
    def achievement_sound(achievement):
        if achievement.key in EPIC_ACHIEVEMENTS:
            return 'victory'
        return ACH_SOUND_BY_TIER.get(achievement.tier, 'ach_small')

    def update_toast(self, dt):
        if self.toast is None:
            if self.achievements.queue:
                self.toast = self.achievements.queue.pop(0)
                self.toast_t = 0.0
                if not self.combo.cue_recent():          # a combo cue just played: keep it clean
                    self.audio.play(self.achievement_sound(self.toast))
            return
        self.toast_t += dt
        if self.toast_t >= TOAST_IN + TOAST_HOLD + TOAST_OUT:
            self.toast = None

    def draw_toast(self, surface):
        if self.toast is None:
            return
        t, a = self.toast_t, self.toast
        height = 56
        if t < TOAST_IN:
            k = ease_out_back(t / TOAST_IN)
        elif t < TOAST_IN + TOAST_HOLD:
            k = 1.0
        else:
            k = 1.0 - ease_out_cubic(clamp((t - TOAST_IN - TOAST_HOLD) / TOAST_OUT, 0, 1))
        width = min(self.disp.width - 16, 380)
        rect = pygame.Rect((self.disp.width - width) // 2, round(lerp(-height - 6, 8, k)), width, height)
        pygame.draw.rect(surface, DARK, rect, border_radius=7)
        pygame.draw.rect(surface, SAND, rect.inflate(-4, -4), border_radius=6)
        icon = self.medal_images[a.tier]
        surface.blit(icon, icon.get_rect(center=(rect.x + 30, rect.centery)))
        text_x = rect.x + 58
        room = rect.right - text_x - 10
        label = self.fit_text('ACHIEVEMENT UNLOCKED!', room, 2, fill=(226, 92, 34))
        name = self.fit_text(a.name, room, 2, fill=WHITE, outline=DARK)
        surface.blit(label, (text_x, rect.y + 8))
        surface.blit(name, (text_x, rect.y + 28))

    def draw_pause(self, surface):
        d, f = self.disp, self.font
        surface.blit(self.overlay('dim', (0, 0, 0), 120), (0, 0))
        cx, cy = d.width // 2, d.ground_y // 2
        title = f.render('PAUSED', 6, WHITE, outline=DARK, shadow=(60, 40, 52))
        surface.blit(title, title.get_rect(center=(cx, cy - 10)))
        if int(self.ui_t * 1.6) % 2 == 0:
            hint = f.render('PRESS P TO RESUME', 2, (255, 236, 160), outline=DARK)
            surface.blit(hint, hint.get_rect(center=(cx, cy + 50)))

    def draw_countdown(self, surface):
        number = max(1, math.ceil(self.resume_cd / 0.5))
        text = self.font.render(number, 10, WHITE, outline=DARK, shadow=(60, 40, 52))
        surface.blit(text, text.get_rect(center=(self.disp.width // 2, self.disp.ground_y // 2)))

    # -- main loop --------------------------------------------------------------
    def run(self):
        while True:
            dt = min(self.clock.tick(FPS) / 1000.0, MAX_DT)
            self.process_events()
            self.update(dt)
            self.draw()
            pygame.display.flip()


def init_pygame():
    try:
        pygame.mixer.pre_init(44100, -16, 2, 512)
    except pygame.error:
        pass
    pygame.init()
    try:
        pygame.mixer.init()
        pygame.mixer.set_num_channels(12)             # long fanfares must not steal wing/hit
    except pygame.error:
        pass                                          # no audio device: play silently


def main():
    init_pygame()
    try:
        game = Game()
    except (FileNotFoundError, pygame.error) as error:
        print(f'Happy Bird could not load its assets from "{ASSET_DIR}": {error}')
        pygame.quit()
        sys.exit(1)
    game.run()


if __name__ == '__main__':
    main()
