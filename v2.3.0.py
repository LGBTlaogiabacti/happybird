"""
Happy Bird v2.3.0 (Player Profile Update) - a Flappy Bird inspired game.

Controls
    SPACE / UP / W / click ... flap (also starts and restarts the game)
    ENTER .................... start / restart
    P or ESC ................. pause (a 3-2-1 countdown follows when resuming)
    C / LEFT / RIGHT ......... change bird (on the start screen)
    (Power-Up mode needs no keys: every power-up works the moment you touch it)
    A or the trophy icon ..... achievements page (on the start screen);
                               ESC / BACKSPACE / the back icon returns,
                               mouse wheel, UP / DOWN or dragging scrolls
    T or the cloud icon ...... weather collection (on the start screen)
    U, the profile icon or the PLAYER PROFILE button ... player profile, level, statistics, history
                               (tabs: LEFT/RIGHT or 1-6, ENTER edits, ESC / the back icon returns)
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
# ---------------------------------------------------------------------------
# Game modes. Classic is the original game; every other mode lives in its own class and
# only talks to the Game through the GameMode hooks. All tunables of Power-Up mode are here.
# ---------------------------------------------------------------------------
SAVE_VERSION = 4
MODE_DEFAULT = 'classic'
POWERUP_KINDS = ('shield', 'slow', 'magnet', 'multiplier')
# The shield is the ONLY defensive resource of Power-Up mode (the old 2nd Chance extra life is gone).
# Every collectible works the moment it is picked up: there is no inventory and nothing to press.
POWERUP = {
    'spawn': {'after_pairs': 2, 'chance': 0.36, 'min_pairs_between': 2, 'pity_pairs': 7,
              'max_on_screen': 2, 'jitter': 22},
    'kinds': {
        # weight = chance to be picked relative to the others. A shield never expires (duration is unused).
        'shield': dict(name='SHIELD', color=(86, 204, 255), weight=30, duration=0.0),
        'slow': dict(name='SLOW MO', color=(178, 128, 255), weight=16, duration=5.0, scale=0.55, ease=0.35),
        'magnet': dict(name='MAGNET', color=(255, 96, 140), weight=18, duration=8.0, radius=130, pull=480),
        'multiplier': dict(name='X2 SCORE', color=(255, 214, 80), weight=20, duration=10.0, factor=2),
    },
}

# ---------------------------------------------------------------------------
# v2.2.0 "Surge": everything you may want to rebalance in Power-Up mode lives in the blocks below.
#   SURGE ............ progression, hit boxes, shields, pipe generation, event scheduler, meteors, particles
#   SURGE_RARITY ..... the four event rarities (weight, rest time after one ends, colour, announce sound)
#   SURGE_EVENTS ..... the 13 random events (one row each; add an event = one row + an effect if it needs one)
# ---------------------------------------------------------------------------
SURGE_RARITY_ORDER = ('common', 'rare', 'epic', 'legendary')
SURGE = {
    # Progressive activation. A phase opens as soon as the run reaches EITHER number: seconds in the air
    # or pipes passed. Phases open in order, so the run always starts calm: sunny, no power-ups, no events.
    'phases': {'weather': {'secs': 14, 'score': 5},
               'powerups': {'secs': 26, 'score': 11},
               'events': {'secs': 44, 'score': 20}},
    # Event rarities beyond Common unlock one after another once the events phase is open.
    'tiers': {'rare': {'secs': 70, 'score': 32},
              'epic': {'secs': 105, 'score': 52},
              'legendary': {'secs': 150, 'score': 78}},
    # Weather in this mode: it starts frozen on Sunny; these weather categories open with the phases/tiers.
    'weather': {'first_change': (6.0, 10.0),            # seconds from the weather phase to the first change
                'first_rarities': ('basic',),           # the very first change is always a gentle one
                'unlock': {'weather': ('basic', 'common'), 'events': ('special',),
                           'rare': ('rare',), 'legendary': ('secret',)}},
    # Power-up pick-up area. radius = sprite_radius * multiplier (+ the bird's own radius): always bigger than
    # the drawn icon. Per-type multipliers; 'max' caps them so a pick-up can never feel unfair.
    'hitbox': {'sprite_radius': 18, 'default': 1.7, 'shield': 1.9, 'slow': 1.7, 'magnet': 1.7,
               'multiplier': 1.7, 'max': 2.4, 'debug': False},
    'shield': {'max': 3, 'grace': 1.1, 'full_bonus': 2,
               'stack_weight': (1.9, 1.0, 0.6, 0.12),   # shield spawn weight multiplier by shields held (0..3)
               'colors': ((86, 204, 255), (128, 164, 255), (196, 148, 255))},
    # Pipe generation (the "difficulty manager"). Spacing levels are multiples of PIPE_SPACING; speed is already
    # part of PIPE_SPACING so the *time* between two pairs is what varies.
    'pipes': {
        'levels': {'relaxed': (1.05, 1.40), 'steady': (0.88, 1.18), 'brisk': (0.74, 0.98), 'tight': (0.64, 0.82)},
        'level_order': ('relaxed', 'steady', 'brisk', 'tight'),
        'stage_scores': (0, 8, 20, 36),                  # score at which stage 0..3 begins
        'stage_weights': ((7, 3, 0, 0), (3, 5, 2, 0), (2, 4, 3, 1), (1, 3, 3, 2)),   # per stage, per level
        'spacing_floor': 0.62, 'spacing_ceiling': 1.65,  # hard limits (multiples of PIPE_SPACING)
        'gap_start': 162, 'gap_end': 128, 'gap_min': 122, 'gap_max': 190, 'gap_ramp_score': 70,
        'gap_jitter': 14,                                # +/- random variation of the gap
        'gap_tight': 136, 'max_tight_run': 2,            # never more than this many narrow gaps in a row
        'gap_comfort': 138,                              # brisk/tight spacing always comes with at least this gap
        # Reachability model used to keep every pair passable: the player needs `reaction` seconds to react
        # and climbs `climb` px/s (a comfortable tapping rate; a fall is limited by gravity itself).
        'reaction': 0.34, 'climb': 270.0, 'fall': 0.8, 'margin': 6,
    },
    'scheduler': {
        'first_delay': 6.0,          # quiet seconds after the events phase opens
        'check_every': 1.2,          # seconds between two rolls
        'chance': 0.38,              # chance that a roll starts an event (once the rest time is over)
        'major_gap': 38.0,           # minimum seconds between two Rare-or-higher events
        'legendary_per_run': 1,
        'warn': 1.6, 'fade_in': 1.4, 'fade_out': 1.8,
        'duration_scale': 1.0,       # multiplies every event duration
        'weights': {'common': 58, 'rare': 24, 'epic': 12, 'legendary': 6},
    },
    'meteor': {'cap': 8, 'speed': (250, 360), 'radius': (7, 11), 'warn': 0.9, 'trail': 7, 'bird_radius': 9,
               'angle': (8, 38), 'aimed': 0.3},
    'fx': {'cap': 150, 'min_quality': 0.4},              # particle pool size (also follows the weather settings)
    'audio': {'min_gap': 0.06, 'mask': 0.18},            # cue throttle: no stacking of loud effects
    'ach': {'untouchable': 30, 'shield_master': 4, 'collector': 10, 'lucky': 3, 'second_layer_hits': 2,
            'star_chance': 0.05},
    'sequences': {'collapse': 7, 'distortion': 8},       # pairs in the special obstacle sequences
}
SURGE_RARITY = {
    'common': dict(name='COMMON', color=(122, 206, 112), rest=9.0, cue='pu_ev_common'),
    'rare': dict(name='RARE', color=(92, 176, 255), rest=16.0, cue='pu_ev_rare'),
    'epic': dict(name='EPIC', color=(192, 124, 255), rest=24.0, cue='pu_ev_epic'),
    'legendary': dict(name='LEGENDARY', color=(255, 192, 60), rest=40.0, cue='pu_ev_legend'),
}
# Event rows. weight = share inside its rarity   dur = (min, max) seconds   cooldown = seconds before the SAME event
# may come back   min_score = never before this many pipes   avoid = weathers it must not stack with
# sequence = special obstacle sequence (the event ends when it has been flown)   effects = (name, options) pairs
SURGE_EVENTS = {
    'strong_wind': dict(name='STRONG WIND', rarity='common', weight=4, dur=(14, 20), cooldown=60, min_score=0,
                        hint='THE WIND PUSHES YOU SIDEWAYS', avoid=('windy',),
                        effects=(('wind', dict(push=26)),)),
    'sudden_fog': dict(name='SUDDEN FOG', rarity='common', weight=3, dur=(14, 20), cooldown=70, min_score=0,
                       hint='VISIBILITY DROPS', avoid=('foggy', 'snowy'),
                       effects=(('fog', dict(alpha=100)),)),
    'turbulence': dict(name='TURBULENCE', rarity='common', weight=3, dur=(12, 18), cooldown=70, min_score=0,
                       hint='THE AIR SHAKES. STAY CALM', avoid=(),
                       effects=(('turbulence', dict(accel=330, jitter=0.14)),)),
    'meteor_shower': dict(name='METEOR SHOWER', rarity='rare', weight=4, dur=(18, 26), cooldown=120, min_score=0,
                          hint='WATCH THE SKY. DODGE THE METEORS', avoid=('meteor_shower', 'cosmic'),
                          effects=(('meteor', dict(interval=(1.3, 2.1), max=4)),)),
    'lightning_storm': dict(name='LIGHTNING STORM', rarity='rare', weight=3, dur=(16, 24), cooldown=110, min_score=0,
                            hint='LIGHTNING STRIKES THE SKY', avoid=('thunderstorm',),
                            effects=(('dark', dict(alpha=60)), ('lightning', dict(gap=(2.4, 4.8))))),
    'heavy_rain': dict(name='HEAVY RAIN', rarity='rare', weight=3, dur=(16, 24), cooldown=110, min_score=0,
                       hint='THE RAIN POURS DOWN', avoid=('rainy', 'thunderstorm', 'snowy'),
                       effects=(('rain', dict(density=1.0)),)),
    'crosswind': dict(name='CROSSWIND', rarity='rare', weight=3, dur=(16, 24), cooldown=110, min_score=0,
                      hint='THE WIND CHANGES DIRECTION', avoid=('windy',),
                      effects=(('wind', dict(push=40, flips=(4.0, 6.0))),)),
    'double_meteor': dict(name='DOUBLE METEOR SHOWER', rarity='epic', weight=3, dur=(20, 28), cooldown=180,
                          min_score=30, hint='METEORS FALL IN WAVES', avoid=('meteor_shower', 'cosmic'),
                          effects=(('meteor', dict(waves=True, per_wave=(2, 3), wave_gap=(2.6, 3.4), max=7)),)),
    'gravity_disturbance': dict(name='GRAVITY DISTURBANCE', rarity='epic', weight=3, dur=(14, 20), cooldown=180,
                                min_score=30, hint='GRAVITY IS NOT ITSELF', avoid=(),
                                effects=(('gravity', dict(light=0.68, heavy=1.30)),)),
    'dark_sky': dict(name='DARK SKY', rarity='epic', weight=3, dur=(16, 24), cooldown=180, min_score=30,
                     hint='THE SKY GOES DARK', avoid=('night', 'aurora', 'cosmic', 'meteor_shower'),
                     effects=(('dark', dict(alpha=150, glow=True)),)),
    'cosmic_collapse': dict(name='COSMIC COLLAPSE', rarity='legendary', weight=2, dur=(30, 44), cooldown=300,
                            min_score=60, hint='THE SKY COLLAPSES. FLY THE SEQUENCE', avoid=('cosmic',),
                            sequence='collapse', effects=(('cosmic', dict()),)),
    'reality_distortion': dict(name='REALITY DISTORTION', rarity='legendary', weight=2, dur=(28, 40), cooldown=300,
                               min_score=60, hint='REALITY BENDS. FOLLOW THE GAPS', avoid=(),
                               sequence='distortion', effects=(('distort', dict()),)),
    'ultimate_storm': dict(name='THE ULTIMATE STORM', rarity='legendary', weight=1, dur=(28, 38), cooldown=400,
                           min_score=70, hint='EVERYTHING AT ONCE', avoid=('rainy', 'thunderstorm', 'snowy'),
                           effects=(('dark', dict(alpha=110)), ('wind', dict(push=34, flips=(3.5, 5.5))),
                                    ('rain', dict(density=1.25)), ('lightning', dict(gap=(1.8, 3.8))),
                                    ('meteor', dict(interval=(1.9, 2.8), max=3)),
                                    ('turbulence', dict(accel=200, jitter=0.1)))),
}
assert all(e['rarity'] in SURGE_RARITY for e in SURGE_EVENTS.values())
assert len(SURGE_EVENTS) == 13, 'Power-Up mode ships exactly 13 random events'
# "The Impossible Run": survive all of these in ONE run.
SURGE_IMPOSSIBLE_RUN = ('meteor_shower', 'lightning_storm', 'double_meteor', 'cosmic_collapse')
# Events that belong to the Classic run only: other modes do not feed them to the (Classic) achievements.
CLASSIC_RUN_EVENTS = frozenset(('score', 'run_start', 'ritual', 'restart', 'play_time', 'phenomenon', 'paused',
                                'night', 'last_second', 'flap', 'death', 'close_streak', 'close_call',
                                'ceiling', 'airtime', 'combo', 'perfect', 'ground_click'))
AUDIO_STEPS = (0, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100)

# ---------------------------------------------------------------------------
# Weather (v2.1.0). EVERYTHING you may want to tune about the weather lives in this block.
#   WEATHER ........ one row per weather type (see the key list below)
#   WEATHER_RARITY . the five categories: relative spawn weight, duration range, label colour
# Add a weather: one row in WEATHER, an icon branch in make_weather_icon, a fx_* method or an
# emitter kind in WeatherScene if it needs a new look, and an achievement row (WEATHER_ACH).
# ---------------------------------------------------------------------------
GAME_VERSION = '2.3.0'
WEATHER_RARITY = {          # weight = relative category weight; dur = seconds (min, max)
    'basic': dict(name='BASIC', weight=55, dur=(25, 45), color=(122, 206, 112)),
    'common': dict(name='COMMON', weight=27, dur=(20, 40), color=(92, 176, 255)),
    'special': dict(name='SPECIAL', weight=12, dur=(18, 35), color=(192, 124, 255)),
    'rare': dict(name='RARE', weight=5, dur=(15, 30), color=(255, 192, 60)),
    'secret': dict(name='SECRET', weight=1, dur=(20, 40), color=(255, 104, 190)),
}
WEATHER_ANTI_REPEAT = 2         # the last N weathers cannot come up again straight away
WEATHER_PITY_STEP = 0.05        # every change without a RARE one adds this to the rare category weight...
WEATHER_PITY_MAX = 1.0          # ...up to this bonus (so x2 at most). SECRET never gets a pity bonus.
WEATHER_FREQUENCY = {'low': 1.6, 'normal': 1.0, 'high': 0.6}      # multiplies every duration
WEATHER_INTENSITY = {'low': 0.45, 'medium': 1.0, 'high': 1.4}     # multiplies particle caps and rates
WEATHER_POOL = 280              # particle objects allocated once and recycled (hard ceiling)
WEATHER_LOW_FPS, WEATHER_OK_FPS = 42.0, 54.0    # below / above these the decorative particles are thinned / restored
WEATHER_NOTE_IN, WEATHER_NOTE_HOLD, WEATHER_NOTE_OUT = 0.35, 2.6, 0.45
WEATHER_LIGHTNING_GAP = (5.0, 12.0)             # seconds between two strikes (never closer than the minimum)
WEATHER_THUNDER_DELAY = (0.5, 1.8)
WEATHER_WIND_PUSHES_BIRD = False                # wind is decoration only (keep False: no unfair physics)

#  key       meaning
#  name/rarity/weight   label, category, weight inside the category
#  fade      seconds a transition into this weather takes   dur: optional (min, max) override
#  sky/sky_a vertical gradient laid over the sky and its opacity   tint: (rgb, alpha) mood over the whole scene
#  night     asks the existing day/night system for the night sky   day_only: sky overlay fades at night
#  clouds    (palette, amount 0-1, speed multiplier)   wind: px/s pushed onto decorative particles
#  fx        named background effects   emit: ((particle kind, spawns per second), ...)   cap: max live particles
#  ambient   (loop name, volume) or None   thunder: random lightning + thunder   hint: shown while locked
WEATHER = {
    'sunny': dict(name='SUNNY', rarity='basic', weight=4, fade=3.0,
                  sky=((0, (70, 150, 255)), (0.7, (150, 210, 255)), (1, (255, 236, 170))), sky_a=60,
                  tint=((255, 238, 176), 22), clouds=('white', 0.4, 1.0), fx=('sun',),
                  emit=(('mote', 5),), cap=20, hint='CLEAR SKIES AWAIT.', day_only=True),
    'cloudy': dict(name='CLOUDY', rarity='basic', weight=3, fade=3.5,
                   sky=((0, (116, 124, 142)), (1, (192, 198, 210))), sky_a=150,
                   tint=((170, 176, 192), 30), clouds=('grey', 1.0, 1.0), fx=(),
                   emit=(('wisp', 2.5),), cap=25, hint='THE SKY GROWS GREY.'),
    'rainy': dict(name='RAINY', rarity='basic', weight=3, fade=3.5,
                  sky=((0, (84, 100, 128)), (1, (150, 168, 192))), sky_a=140,
                  tint=((104, 128, 164), 50), clouds=('grey', 1.0, 1.2), fx=(),
                  emit=(('rain', 150),), cap=140, ambient=('rain', 0.55), hint='LISTEN FOR DROPS.'),
    'windy': dict(name='WINDY', rarity='common', weight=3, fade=3.0,
                  sky=((0, (108, 168, 230)), (1, (214, 228, 242))), sky_a=70,
                  tint=((204, 218, 232), 16), clouds=('white', 1.0, 3.4), fx=(), wind=-220,
                  emit=(('wind', 15), ('leaf', 6)), cap=70, ambient=('wind', 0.5), hint='SOMETHING BLOWS BY.'),
    'foggy': dict(name='FOGGY', rarity='common', weight=2, fade=4.0,
                  sky=((0, (166, 174, 188)), (1, (222, 226, 232))), sky_a=150,
                  tint=((206, 212, 220), 36), clouds=('grey', 0.3, 0.5), fx=('fog',),
                  emit=(('mote', 2),), cap=15, hint='VISION FADES AWAY.'),
    'sunset': dict(name='SUNSET', rarity='common', weight=3, fade=4.5,
                   sky=((0, (66, 48, 128)), (0.35, (204, 92, 152)), (0.7, (255, 152, 82)), (1, (255, 216, 112))),
                   sky_a=178, tint=((255, 150, 92), 30), clouds=('warm', 0.7, 1.0), fx=('sunset_sun',),
                   emit=(('mote', 3),), cap=25, hint='THE DAY SAYS GOODBYE.', day_only=True),
    'night': dict(name='NIGHT', rarity='common', weight=3, fade=4.5,
                  sky=((0, (8, 12, 46)), (0.6, (24, 30, 88)), (1, (54, 40, 112))), sky_a=150,
                  tint=((30, 40, 104), 40), clouds=('night', 0.35, 0.6), fx=('stars', 'moon'), night=True,
                  emit=(('glimmer', 6),), cap=100, hint='WHEN THE MOON RISES.'),
    'snowy': dict(name='SNOWY', rarity='special', weight=3, fade=4.0,
                  sky=((0, (150, 172, 204)), (1, (228, 238, 252))), sky_a=140,
                  tint=((200, 222, 248), 42), clouds=('grey', 0.8, 0.7), fx=('snowcover',),
                  emit=(('snow', 28),), cap=100, ambient=('snow', 0.28), hint='A WHITE SILENCE.'),
    'thunderstorm': dict(name='THUNDERSTORM', rarity='special', weight=2, fade=4.0,
                         sky=((0, (32, 36, 60)), (1, (84, 94, 120))), sky_a=192,
                         tint=((54, 64, 98), 72), clouds=('dark', 1.0, 1.6), fx=('lightning',), wind=-90,
                         emit=(('storm_rain', 210),), cap=180, ambient=('rain', 0.75), thunder=True,
                         hint='THE SKY ROARS.'),
    'rainbow': dict(name='RAINBOW', rarity='special', weight=3, fade=4.0,
                    sky=((0, (100, 180, 255)), (1, (255, 242, 204))), sky_a=60,
                    tint=((255, 250, 224), 20), clouds=('white', 0.6, 0.8), fx=('rainbow',),
                    emit=(('sparkle', 5),), cap=30, hint='AFTER THE LIGHT RAIN.', day_only=True),
    'aurora': dict(name='AURORA', rarity='rare', weight=3, fade=5.0,
                   sky=((0, (6, 10, 40)), (0.55, (12, 36, 72)), (1, (36, 24, 82))), sky_a=172,
                   tint=((20, 40, 84), 34), clouds=('night', 0.0, 0.5), fx=('stars', 'aurora'), night=True,
                   emit=(('glimmer', 8),), cap=80, hint='COLORS ON A DARK SKY.'),
    'meteor_shower': dict(name='METEOR SHOWER', rarity='rare', weight=3, fade=5.0,
                          sky=((0, (4, 6, 28)), (1, (32, 26, 72))), sky_a=172,
                          tint=((22, 26, 70), 34), clouds=('night', 0.0, 0.5), fx=('stars',), night=True,
                          emit=(('meteor', 1.7), ('glimmer', 3)), cap=45, hint='MAKE A WISH.'),
    'cherry_blossom': dict(name='CHERRY BLOSSOM', rarity='rare', weight=3, fade=4.5,
                           sky=((0, (255, 188, 214)), (0.7, (255, 226, 236)), (1, (255, 242, 228))), sky_a=96,
                           tint=((255, 192, 218), 36), clouds=('pink', 0.7, 0.8), fx=(), wind=-30,
                           emit=(('petal', 14),), cap=100, hint='SOFT PINK DRIFTS.', day_only=True),
    'cosmic': dict(name='COSMIC', rarity='secret', weight=1, fade=6.5,
                   sky=((0, (2, 2, 16)), (0.5, (22, 8, 54)), (1, (50, 14, 82))), sky_a=215,
                   tint=((40, 16, 84), 38), clouds=('night', 0.0, 0.5),
                   fx=('stars_dense', 'nebula', 'galaxy'), night=True,
                   emit=(('cosmic_glow', 20), ('meteor', 0.3)), cap=120, hint='NO HINTS HERE.'),
}
WEATHER_ORDER = tuple(WEATHER)                                  # the order of the catalogue / collection
WEATHER_BY_RARITY = {r: tuple(w for w in WEATHER if WEATHER[w]['rarity'] == r) for r in WEATHER_RARITY}
WEATHER_COUNT = len(WEATHER)
assert WEATHER_COUNT == 14, 'the weather catalogue must hold exactly 14 types'
assert all(w['rarity'] in WEATHER_RARITY for w in WEATHER.values())
CLOUD_COLORS = {'white': (250, 250, 255), 'grey': (172, 178, 192), 'dark': (70, 76, 98),
                'warm': (255, 196, 150), 'night': (62, 72, 118), 'pink': (255, 214, 226)}
WEATHER_ROWS = (('w_effects', 'WEATHER EFFECTS'), ('w_particles', 'WEATHER PARTICLES'),
                ('w_intensity', 'INTENSITY'), ('w_sounds', 'WEATHER SOUNDS'),
                ('w_volume', 'WEATHER VOLUME'), ('w_frequency', 'FREQUENCY'))
WEATHER_CYCLE_KEYS = ('w_intensity', 'w_frequency')
# Optional sound files go in assets/weather/audio/<name>.ogg; without them the cue is synthesised.
WEATHER_DISCOVER_CUE = {'aurora': 'wx_aurora', 'meteor_shower': 'wx_meteor', 'cosmic': 'wx_cosmic'}

GHOST_ROWS = (('enabled', 'GHOST'), ('opacity', 'OPACITY'), ('color', 'COLOR'),
              ('trail', 'PARTICLE TRAIL'), ('glow', 'GLOW'), ('notes', 'COMPARISON ALERTS'))
SETTINGS_ITEMS = ((('head', 'GHOST REPLAY', None), ('preview', None, None))
                  + tuple(('row', key, label) for key, label in GHOST_ROWS)
                  + (('head', 'AUDIO', None), ('row', 'master', 'SOUND VOLUME'), ('row', 'powerup', 'POWER-UP SOUNDS'))
                  + (('head', 'WEATHER', None),) + tuple(('row', key, label) for key, label in WEATHER_ROWS))
SETTINGS_KEYS = tuple(key for kind, key, _ in SETTINGS_ITEMS if kind == 'row')
STEPPER_KEYS = ('opacity', 'master', 'powerup', 'w_volume')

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
    # Version 4 added 'profile' (Player Profile: XP, level, statistics, records, run history, see
    # profile_system.py); v3 saves migrate untouched and keep their old file as <save>.v3.bak.
    # Version 3 added 'weather' (discovered weather, counters, weather options); v2 saves migrate untouched.
    # Version 2 added 'version', 'modes' (the selected mode + each extra mode's own data) and
    # 'audio'. Everything Classic has always stored (best, stats, ...) keeps its old place.
    #
    # Reliability (v4): the file is written to a temporary file and swapped in (a crash can never leave
    # half a save), the previous good copy is kept as <save>.bak, an unreadable file is recovered from
    # that backup, and a file that cannot be read is renamed aside (<save>.corrupt) instead of being
    # overwritten with empty defaults. Keys this version does not know are kept and written back.
    DEFAULTS = {'version': SAVE_VERSION, 'best': 0, 'skin': 0, 'muted': False,
                'unlocked': [], 'skins_seen': [], 'pipes_total': 0,
                'stats': {}, 'seen': [], 'secrets': [], 'history': [], 'ghost': {},
                'modes': {'selected': MODE_DEFAULT}, 'audio': {},
                'weather': {'discovered': [], 'total_discoveries': 0, 'last_weather': None, 'weather_changes': 0},
                'profile': {}}

    def __init__(self, path=None):
        self.path = SAVE_PATH if path is None else path
        self.data = copy.deepcopy(self.DEFAULTS)
        self.extra = {}                                      # keys written by a newer version: kept as they are
        self.loaded_version = SAVE_VERSION                   # a brand-new profile needs no migration
        self.fresh = True                                    # no earlier save file was found
        self.recovered_from = None                           # 'backup' when the main file was unreadable
        loaded = self._read(self.path)
        if loaded is None and self.path.exists():            # unreadable: try the backup, keep the broken file
            self._keep_corrupt()
            loaded = self._read(self._sibling('.bak'))
            if loaded is not None:
                self.recovered_from = 'backup'
        if loaded is not None:
            self.fresh = False
            version = loaded.get('version', 1)
            self.loaded_version = version if isinstance(version, int) and not isinstance(version, bool) else 1
            for key, default in self.DEFAULTS.items():
                value = loaded.get(key, default)
                if isinstance(value, type(default)):
                    self.data[key] = copy.deepcopy(value)
            self.extra = {k: v for k, v in loaded.items() if k not in self.DEFAULTS}
        self.migrate()

    def _sibling(self, suffix):
        return self.path.with_name(self.path.name + suffix)

    @staticmethod
    def _read(path):
        try:
            loaded = json.loads(path.read_text(encoding='utf-8'))
        except (OSError, ValueError):
            return None
        return loaded if isinstance(loaded, dict) else None

    def _keep_corrupt(self):
        try:
            target = self._sibling('.corrupt')
            if target.exists():
                target = self._sibling('.corrupt.%d' % int(time.time()))
            self.path.replace(target)
        except OSError:
            pass

    def migrate(self):
        """Bring an older save up to SAVE_VERSION without losing anything: the old file is copied
        aside once, new fields get defaults, and unreadable mode data falls back to its defaults."""
        if self.loaded_version < SAVE_VERSION:
            try:
                backup = self.path.with_name('%s.v%d.bak' % (self.path.name, self.loaded_version))
                if self.path.exists() and not backup.exists():
                    backup.write_bytes(self.path.read_bytes())
            except OSError:
                pass
        modes = self.data['modes']
        if not isinstance(modes.get('selected'), str):
            modes['selected'] = MODE_DEFAULT
        self.data['version'] = SAVE_VERSION

    def __getitem__(self, key):
        return self.data[key]

    def set(self, durable=False, **values):
        """Store values and write the file. durable=True (run end, level-up, quit) also forces the bytes
        to disk and refreshes the .bak copy; the cheaper normal write is still atomic."""
        self.data.update(values)
        payload = dict(self.extra)
        payload.update(self.data)
        tmp = self._sibling('.tmp')
        try:
            text = json.dumps(payload, separators=(',', ':'))
            with open(str(tmp), 'w', encoding='utf-8') as handle:
                handle.write(text)
                if durable:
                    handle.flush()
                    try:
                        os.fsync(handle.fileno())
                    except OSError:
                        pass
            if durable and self.path.exists():
                try:
                    self._sibling('.bak').write_bytes(self.path.read_bytes())    # last good copy
                except OSError:
                    pass
            try:
                os.replace(str(tmp), str(self.path))
            except OSError:                                  # e.g. the file is briefly locked: plain write
                self.path.write_text(text, encoding='utf-8')
        except (OSError, TypeError, ValueError):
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
    '%': ('##..#', '##..#', '...#.', '..#..', '.#...', '#..##', '#..##'),
    '(': ('...#.', '..#..', '.#...', '.#...', '.#...', '..#..', '...#.'),
    ')': ('.#...', '..#..', '...#.', '...#.', '...#.', '..#..', '.#...'),
    '<': ('...#.', '..#..', '.#...', '#....', '.#...', '..#..', '...#.'),
    '#': ('.#.#.', '.#.#.', '#####', '.#.#.', '#####', '.#.#.', '.#.#.'),
    '*': ('.....', '#.#.#', '.###.', '#####', '.###.', '#.#.#', '.....'),
    '=': ('.....', '.....', '#####', '.....', '#####', '.....', '.....'),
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
    # Power-Up mode cues: name -> (file in assets/audio or None, volume, synth recipe). The recipe is
    # (start s, length s, Hz from, Hz to, volume, wave) per voice and is used when the file is absent,
    # so the mode always has sound. Cues starting with 'pu_' follow the Power-Up volume setting.
    POWERUP_CUES = {
        'pu_collect': ('item-get', 0.5, ((0.0, 0.09, 880, 1320, 0.5, 'sine'), (0.07, 0.17, 1320, 1760, 0.45, 'sine'))),
        'pu_shield': ('success-vibraphone-triad', 0.5, ((0.0, 0.4, 500, 1000, 0.4, 'sine'), (0.05, 0.35, 750, 1500, 0.3, 'sine'))),
        'pu_break': (None, 0.55, ((0.0, 0.2, 0, 0, 0.5, 'noise'), (0.0, 0.28, 700, 160, 0.4, 'square'))),
        'pu_slow': (None, 0.5, ((0.0, 0.7, 1000, 140, 0.45, 'sine'), (0.0, 0.7, 1008, 146, 0.3, 'sine'))),
        'pu_magnet': (None, 0.45, ((0.0, 0.2, 330, 520, 0.3, 'square'), (0.18, 0.28, 520, 780, 0.3, 'square'))),
        'pu_mult': ('coin-shower', 0.5, ((0.0, 0.1, 660, 660, 0.4, 'sine'), (0.07, 0.1, 880, 880, 0.4, 'sine'),
                                         (0.14, 0.1, 1100, 1100, 0.4, 'sine'), (0.21, 0.2, 1320, 1320, 0.4, 'sine'))),
        'pu_shield2': ('gem-sparkle', 0.45, ((0.0, 0.3, 700, 1400, 0.35, 'sine'), (0.08, 0.3, 1050, 2100, 0.3, 'sine'))),
        'pu_shield3': ('level-up-bells', 0.5, ((0.0, 0.3, 800, 1600, 0.35, 'sine'), (0.1, 0.3, 1200, 2400, 0.3, 'sine'),
                                               (0.2, 0.4, 1600, 3200, 0.25, 'sine'))),
        'pu_shield_full': ('correct-answer-ding', 0.4, ((0.0, 0.12, 1200, 1200, 0.35, 'sine'),
                                                       (0.1, 0.2, 1500, 1500, 0.3, 'sine'))),
        'pu_weather': (None, 0.3, ((0.0, 0.7, 0, 0, 0.1, 'noise'), (0.0, 0.6, 260, 480, 0.14, 'sine'))),
        'pu_phase': ('power-up-charge', 0.3, ((0.0, 0.25, 600, 1200, 0.3, 'sine'),)),
        'pu_meteor': (None, 0.3, ((0.0, 0.5, 2200, 500, 0.22, 'sine'), (0.0, 0.3, 0, 0, 0.08, 'noise'))),
        'pu_impact': (None, 0.45, ((0.0, 0.18, 0, 0, 0.4, 'noise'), (0.0, 0.25, 160, 50, 0.45, 'sine'))),
        'pu_ev_common': ('task-complete-pop', 0.35, ((0.0, 0.15, 660, 880, 0.3, 'sine'), (0.1, 0.2, 880, 1100, 0.3, 'sine'))),
        'pu_ev_rare': ('gem-sparkle', 0.4, ((0.0, 0.25, 784, 988, 0.3, 'sine'), (0.1, 0.3, 988, 1319, 0.3, 'sine'),
                                           (0.2, 0.35, 1319, 1568, 0.25, 'sine'))),
        'pu_ev_epic': ('level-up-bells', 0.5, ((0.0, 0.35, 523, 1046, 0.35, 'sine'), (0.12, 0.35, 784, 1568, 0.3, 'sine'),
                                              (0.25, 0.45, 1046, 2093, 0.3, 'sine'), (0.0, 0.5, 130, 200, 0.3, 'sine'))),
        'pu_ev_legend': ('treasure-chest-reveal', 0.55, ((0.0, 0.9, 110, 220, 0.4, 'sine'), (0.2, 0.5, 659, 1319, 0.3, 'sine'),
                                                        (0.4, 0.5, 880, 1760, 0.3, 'sine'), (0.6, 0.7, 1319, 2637, 0.25, 'sine'))),
        'pu_ev_cosmic': (None, 0.6, ((0.0, 1.8, 90, 180, 0.5, 'sine'), (0.0, 1.8, 92, 185, 0.4, 'sine'),
                                     (0.4, 1.4, 330, 990, 0.25, 'sine'), (0.9, 0.5, 1320, 1760, 0.25, 'sine'),
                                     (1.2, 0.6, 1760, 2640, 0.2, 'sine'))),
        'pu_ev_storm': (None, 0.6, ((0.0, 1.2, 0, 0, 0.25, 'noise'), (0.0, 1.4, 70, 140, 0.5, 'sine'),
                                    (0.3, 0.9, 330, 880, 0.2, 'square'), (0.7, 0.7, 660, 1760, 0.2, 'sine'))),
        'pu_discover': ('secret-found', 0.5, ((0.0, 0.3, 880, 1320, 0.3, 'sine'), (0.12, 0.4, 1320, 1980, 0.3, 'sine'))),
        'pu_deny': (None, 0.4, ((0.0, 0.13, 180, 140, 0.45, 'square'),)),
        'pu_end': (None, 0.3, ((0.0, 0.18, 700, 400, 0.3, 'sine'),)),
    }

    # Weather cues: name -> (optional file in assets/weather/audio, volume, synth recipe). 'wx_' cues follow the Weather volume.
    WEATHER_CUES = {
        'wx_discover': (None, 0.5, ((0.0, 0.25, 784, 784, 0.4, 'sine'), (0.1, 0.25, 988, 988, 0.4, 'sine'),
                                    (0.2, 0.45, 1175, 1175, 0.4, 'sine'))),
        'wx_change': (None, 0.35, ((0.0, 0.6, 0, 0, 0.12, 'noise'), (0.0, 0.55, 300, 520, 0.18, 'sine'))),
        'wx_aurora': ('aurora', 0.5, ((0.0, 0.9, 440, 660, 0.3, 'sine'), (0.12, 0.9, 554, 830, 0.25, 'sine'),
                                      (0.24, 1.0, 660, 990, 0.22, 'sine'), (0.36, 1.1, 880, 1320, 0.18, 'sine'))),
        'wx_meteor': ('meteor', 0.5, ((0.0, 0.5, 2400, 600, 0.3, 'sine'), (0.1, 0.35, 3000, 900, 0.2, 'sine'),
                                      (0.0, 0.35, 0, 0, 0.1, 'noise'), (0.35, 0.3, 1568, 2093, 0.2, 'sine'))),
        'wx_cosmic': ('cosmic', 0.6, ((0.0, 1.8, 90, 180, 0.5, 'sine'), (0.0, 1.8, 92, 185, 0.4, 'sine'),
                                      (0.4, 1.4, 330, 990, 0.25, 'sine'), (0.9, 0.5, 1320, 1760, 0.25, 'sine'),
                                      (1.2, 0.6, 1760, 2640, 0.2, 'sine'), (1.5, 0.8, 2093, 2093, 0.18, 'sine'))),
    }

    # Player Profile cues (synthesised: no file needed; a file with the same stem in assets/audio would win).
    PROFILE_CUES = {
        'lv_up': ('level-up-fanfare', 0.6, ((0.0, 0.2, 523, 523, 0.35, 'sine'), (0.09, 0.2, 659, 659, 0.35, 'sine'),
                                           (0.18, 0.2, 784, 784, 0.35, 'sine'), (0.27, 0.22, 1046, 1046, 0.35, 'sine'),
                                           (0.38, 0.7, 1318, 1318, 0.35, 'sine'), (0.38, 0.7, 1046, 1046, 0.18, 'square'),
                                           (0.0, 0.6, 131, 196, 0.3, 'sine'), (0.45, 0.6, 2093, 2093, 0.12, 'sine'))),
        'xp_tick': (None, 0.3, ((0.0, 0.06, 1500, 1800, 0.3, 'sine'),)),
    }

    def __init__(self, muted=False):
        self.muted = muted
        self.sounds = {}
        self.base_volume = {}                        # name -> volume the cue was designed with
        self.master = 1.0                            # the player's volume settings (1.0 = as designed)
        self.group_volume = {'powerup': 1.0, 'weather': 1.0}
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
        for name, (stem, volume, recipe) in self.POWERUP_CUES.items():
            self.sounds[name] = (self._load(stem, volume, ('ogg',)) if stem else None) or self._synth(recipe)
            self.base_volume[name] = volume
        for name, (stem, volume, recipe) in self.WEATHER_CUES.items():
            self.sounds[name] = (self._load(stem, volume, ('ogg',), ('weather', 'audio')) if stem else None) or self._synth(recipe)
            self.base_volume[name] = volume
        for name, (stem, volume, recipe) in self.PROFILE_CUES.items():
            self.sounds[name] = (self._load(stem, volume, ('ogg',)) if stem else None) or self._synth(recipe)
            self.base_volume[name] = volume
        self.sounds['wx_thunder'] = self._load('thunder', 0.7, ('ogg',), ('weather', 'audio')) or self._make_thunder()
        self.base_volume['wx_thunder'] = 0.7
        self.sounds['pu_thunder'] = self.sounds['wx_thunder']      # the Lightning Storm event shares the thunder
        self.base_volume['pu_thunder'] = 0.6
        self.loops, self.loop_channels = {}, {}              # ambient loops: name -> Sound, name -> Channel
        for name, args in (('rain', (1.2, 0.35, 0.8, 0.0, 1)), ('wind', (2.4, 0.03, 1.0, 0.6, 2)),
                           ('snow', (1.6, 0.08, 0.5, 0.3, 3))):
            self.loops[name] = self._load('ambient-' + name, 1.0, ('ogg',), ('weather', 'audio')) or self._noise_loop(*args)
        for name, sound in self.sounds.items():              # every cue remembers its designed volume
            if sound is not None and name not in self.base_volume:
                self.base_volume[name] = sound.get_volume()

    @staticmethod
    def _load(stem, volume, extensions, folder=('audio',)):
        if not pygame.mixer.get_init():
            return None
        for ext in extensions:
            path = ASSET_DIR.joinpath(*folder) / f'{stem}.{ext}'
            if path.exists():
                try:
                    sound = pygame.mixer.Sound(str(path))
                    sound.set_volume(volume)
                    return sound
                except pygame.error:
                    pass
        return None

    @staticmethod
    def _synth(parts):
        """Build a short effect from simple voices (see POWERUP_CUES). Returns None without a mixer."""
        init = pygame.mixer.get_init()
        if not init or init[1] != -16:
            return None
        freq, _, channels = init
        rng = random.Random(7)                       # private: never touches the game's random numbers
        total = max(start + length for start, length, *_ in parts)
        mix = [0.0] * (int(freq * total) + 2)
        for start, length, f0, f1, volume, wave in parts:
            first, count, phase = int(start * freq), int(length * freq), 0.0
            for i in range(count):
                k = i / count
                phase += math.tau * (f0 + (f1 - f0) * k) / freq
                env = min(1.0, i / (0.008 * freq)) * (1.0 - k) ** 1.6
                if wave == 'noise':
                    s = rng.uniform(-1.0, 1.0)
                elif wave == 'square':
                    s = 1.0 if math.sin(phase) >= 0 else -1.0
                else:
                    s = math.sin(phase)
                mix[first + i] += s * env * volume * 0.5
        samples = array('h')
        for value in mix:
            v = int(clamp(value, -1.0, 1.0) * 32767)
            for _ in range(channels):
                samples.append(v)
        try:
            return pygame.mixer.Sound(buffer=samples.tobytes())
        except (pygame.error, TypeError, ValueError):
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

    @staticmethod
    def _noise_loop(seconds, smooth, amp, wobble, seed):
        """A seamless ambient loop of filtered noise (rain / wind / snow), synthesised: no file needed."""
        init = pygame.mixer.get_init()
        if not init or init[1] != -16:
            return None
        freq, _, channels = init
        n, fade = int(freq * seconds), int(freq * 0.12)
        rng = random.Random(seed)
        low, raw = 0.0, []
        for _ in range(n + fade):
            low += (rng.uniform(-1.0, 1.0) - low) * smooth
            raw.append(low)
        peak = max(abs(v) for v in raw) or 1.0
        samples = array('h')
        for i in range(n):
            v = raw[i] if i >= fade else raw[i] * (i / fade) + raw[n + i] * (1 - i / fade)    # crossfade = no click
            lfo = 1.0 - wobble + wobble * (0.5 + 0.5 * math.sin(math.tau * 2 * i / n))
            value = int(clamp(v / peak * amp * lfo, -1.0, 1.0) * 32767)
            for _ in range(channels):
                samples.append(value)
        try:
            return pygame.mixer.Sound(buffer=samples.tobytes())
        except (pygame.error, TypeError, ValueError):
            return None

    @staticmethod
    def _make_thunder():
        """A distant rumble: a short crack, then low filtered noise that rolls away."""
        init = pygame.mixer.get_init()
        if not init or init[1] != -16:
            return None
        freq, _, channels = init
        rng = random.Random(5)
        low = low2 = 0.0
        samples = array('h')
        for i in range(int(freq * 2.4)):
            t = i / freq
            noise = rng.uniform(-1.0, 1.0)
            low += (noise - low) * 0.04
            low2 += (low - low2) * 0.25
            env = math.exp(-t * 1.5) * (1 + 0.5 * math.sin(t * 7)) * min(1.0, t * 25)
            value = int(clamp(low2 * 14 * env + noise * math.exp(-t * 28) * 0.4, -1.0, 1.0) * 0.85 * 32767)
            for _ in range(channels):
                samples.append(value)
        try:
            return pygame.mixer.Sound(buffer=samples.tobytes())
        except (pygame.error, TypeError, ValueError):
            return None

    def set_ambience(self, targets):
        """Fade the weather loops: targets maps a loop name to its 0..1 level. Mute, Master and Weather
        volume are applied here; a loop is only ever started once (no overlapping copies)."""
        for name, sound in self.loops.items():
            if sound is None:
                continue
            level = targets.get(name, 0.0)
            vol = 0.0 if self.muted else min(1.0, level * self.master * self.group_volume['weather'])
            channel = self.loop_channels.get(name)
            if vol <= 0.003:
                if channel is not None:
                    channel.stop()
                    del self.loop_channels[name]
                continue
            try:
                if channel is None or not channel.get_busy() or channel.get_sound() is not sound:
                    channel = self.loop_channels[name] = sound.play(loops=-1)
                if channel is not None:
                    channel.set_volume(vol)
            except pygame.error:
                self.loop_channels.pop(name, None)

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
                group = 'powerup' if name.startswith('pu_') else 'weather' if name.startswith('wx_') else None
                scale = self.master * (self.group_volume[group] if group else 1.0)
                sound.set_volume(min(1.0, self.base_volume.get(name, 1.0) * scale))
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

    def step(self, dt, gravity=GRAVITY):
        """Advance the physics. Returns True if the bird just bumped the sky."""
        self.vy = min(self.vy + gravity * dt, TERMINAL_SPEED)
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
#   pu_collect  total, run, magnet_run       Power-Up mode: an item was collected
#   pu_use      kind, distinct_run           an ability was activated (shields too)
#   pu_shields  count, max, overflow         the shield stack changed (overflow = picked up at the maximum)
#   pu_block    count_run, left              a shield absorbed a hit
#   pu_score    score, kinds, mult_passes, pipes, lost, gained     after every pipe in Power-Up mode
#   pu_weather_done                          the first weather change of a run was survived
#   pu_event    id, rarity, first            a random event started
#   pu_event_done  id, rarity, survived, ids a random event was survived (survived = events this run)
#   pu_easter   total                        the hidden star was found
#   unlock      any achievement was just unlocked (for meta achievements)
# ---------------------------------------------------------------------------
SECRET_HINT = 'A true secret. No hints here.'

GROUPS = (
    ('CLASSIC', 'CLASSIC FLIGHT'),
    ('COMBO', 'COMBO MASTERY'),
    ('POWER', 'POWER-UP MODE'),
    ('SURGE', 'POWER-UP: SURGE'),
    ('WEATHER', 'WEATHER DISCOVERIES'),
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
ORDINARY_GROUPS = ('CLASSIC', 'COMBO', 'POWER', 'I', 'II', 'III', 'IV', 'V', 'VI', 'VII')   # for "The Completionist"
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


def _total_core(n):
    """Like _total, but the v2.1 weather achievements do not count (keeps 'The 99th Secret' where it was)."""
    return lambda g, **_: sum(1 for a in g.achievements.catalog if a.group not in ('WEATHER', 'SURGE') and g.achievements.has(a.key)) >= n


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
    + _make('POWER', [
        ('pu_first', 'First Collection', 'Something shiny ahead', 'Collect your first power-up.',
         'bronze', 'pu_collect', _ge('total', 1)),
        ('pu_shield', 'Protected Flight', 'Bubble up', 'Let a Shield absorb a crash.',
         'bronze', 'pu_block', None),
        ('pu_slow', 'Time Bender', 'Bend the clock', 'Activate Slow Motion.',
         'bronze', 'pu_use', _kind('slow')),
        ('pu_collector', 'Collector', 'Gotta catch them all', 'Collect 25 power-ups in total.',
         'silver', 'pu_collect', _ge('total', 25)),
        ('pu_user', 'Power User', 'Try everything', 'Activate 3 different abilities in one run.',
         'silver', 'pu_use', _ge('distinct_run', 3)),
        ('pu_second', 'Second Chance', 'Everyone deserves one', 'Let shields save you twice in one run.',
         'silver', 'pu_block', lambda g, count_run, **_: count_run >= SURGE['ach']['second_layer_hits']),
        ('pu_magnetic', 'Magnetic Pull', 'Let them come to you', 'Collect 3 power-ups with Magnet in a run.',
         'silver', 'pu_collect', _ge('magnet_run', 3)),
        ('pu_master', 'Master of Powers', 'Skill and gadgets', 'Score 30 with 4 abilities in a single run.',
         'gold', 'pu_score', lambda g, score, kinds, **_: score >= 30 and kinds >= 4),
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
         'platinum', 'unlock', _total_core(99)),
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

# -- Weather discoveries (v2.1.0). Event 'weather_discovered': weather (id), rarity, first (bool).
def _wx_is(wid):
    return lambda g, weather, **_: weather == wid


def _wx_count(n):
    return lambda g, **_: g.weather.tracker.count >= n


WEATHER_ACH = [Achievement(*row[:5], event='weather_discovered', test=row[5], group='WEATHER', secret=row[6])
               for row in (
    ('weather_sunny', 'Sunny Day', 'The sky smiles back', 'Discover Sunny weather.', 'bronze', _wx_is('sunny'), False),
    ('weather_cloudy', 'Under the Clouds', 'A grey blanket rolls in', 'Discover Cloudy weather.', 'bronze', _wx_is('cloudy'), False),
    ('weather_rainy', 'Rainy Days', 'Listen for the drops', 'Discover Rainy weather.', 'bronze', _wx_is('rainy'), False),
    ('weather_windy', 'Feel the Wind', 'Something is blowing by', 'Discover Windy weather.', 'bronze', _wx_is('windy'), False),
    ('weather_foggy', 'Lost in the Fog', 'The world fades away', 'Discover Foggy weather.', 'silver', _wx_is('foggy'), False),
    ('weather_sunset', 'Golden Hour', 'The day says goodbye', 'Discover Sunset weather.', 'silver', _wx_is('sunset'), False),
    ('weather_night', 'Night Explorer', 'When the moon takes over', 'Discover Night weather.', 'silver', _wx_is('night'), False),
    ('weather_snowy', 'Winter Visitor', 'A white silence falls', 'Discover Snowy weather.', 'silver', _wx_is('snowy'), False),
    ('weather_thunderstorm', 'Storm Chaser', 'The sky has something to say', 'Discover Thunderstorm weather.', 'gold', _wx_is('thunderstorm'), False),
    ('weather_rainbow', 'Somewhere Over the Rainbow', 'Light after the rain', 'Discover Rainbow weather.', 'gold', _wx_is('rainbow'), False),
    ('weather_aurora', 'Northern Lights', 'Colors dance on a dark sky', 'Discover Aurora weather.', 'gold', _wx_is('aurora'), False),
    ('weather_meteor', 'Wish Upon a Star', 'Make a wish', 'Discover Meteor Shower weather.', 'gold', _wx_is('meteor_shower'), False),
    ('weather_cherry_blossom', 'Spring Memories', 'Soft pink drifts by', 'Discover Cherry Blossom weather.', 'gold', _wx_is('cherry_blossom'), False),
    ('weather_cosmic', 'Beyond the Universe', '', 'Discover Cosmic weather.', 'platinum', _wx_is('cosmic'), True),
    ('weather_watcher', 'Weather Watcher', 'Five skies are better than one', 'Discover 5 different weather types.', 'silver', _wx_count(5), False),
    ('weather_climate', 'Climate Explorer', 'Ten skies and counting', 'Discover 10 different weather types.', 'gold', _wx_count(10), False),
    ('weather_master', 'Master of Weather', 'Every sky, every season', 'Discover all 14 weather types.', 'platinum', _wx_count(WEATHER_COUNT), False),
)]
assert len(WEATHER_ACH) == 17
WEATHER_ACH_KEY = {wid: ('weather_meteor' if wid == 'meteor_shower' else 'weather_' + wid) for wid in WEATHER}
# -- Power-Up: Surge (v2.2.0). Needs the events listed at the top of this block.
def _event_is(*ids):
    return lambda g, id, **_: id in ids


SURGE_ACH = _make('SURGE', [
    ('sg_boost', 'First Boost', 'Something shiny ahead', 'Collect your first power-up.',
     'bronze', 'pu_collect', _ge('total', 1)),
    ('sg_collector', 'Power Collector', 'Gather them up', 'Collect 10 power-ups in one run.',
     'silver', 'pu_collect', lambda g, run, **_: run >= SURGE['ach']['collector']),
    ('sg_equipped', 'Fully Equipped', 'Nothing left to carry', 'Pick up a shield while all three are full.',
     'silver', 'pu_shields', lambda g, overflow, **_: overflow),
    ('sg_untouchable', 'Untouchable', 'Not a scratch', 'Pass 30 pipes with a shield and never use one.',
     'gold', 'pu_score', lambda g, pipes, lost, gained, **_: pipes >= SURGE['ach']['untouchable'] and lost == 0 and gained >= 1),
    ('sg_second_layer', 'Second Layer', 'Two are better than one', 'Hold two shields at once.',
     'bronze', 'pu_shields', _ge('count', 2)),
    ('sg_triple', 'Triple Protection', 'Wrapped in light', 'Hold three shields at once.',
     'silver', 'pu_shields', _ge('count', 3)),
    ('sg_shield_master', 'Shield Master', 'Hits are just bruises', 'Survive 4 hits with shields in one run.',
     'gold', 'pu_block', lambda g, count_run, **_: count_run >= SURGE['ach']['shield_master']),
    ('sg_weather', 'Weather Survivor', 'The sky is changing', 'Survive your first weather change in a run.',
     'bronze', 'pu_weather_done', None),
    ('sg_thunder', 'Thunder Rider', 'Fly through the flashes', 'Survive a Lightning Storm.',
     'silver', 'pu_event_done', _event_is('lightning_storm')),
    ('sg_meteor', 'Meteor Dodger', 'Mind the falling stars', 'Survive a Meteor Shower.',
     'silver', 'pu_event_done', _event_is('meteor_shower', 'double_meteor')),
    ('sg_cosmic', 'Cosmic Survivor', 'The sky folds in', 'Survive Cosmic Collapse.',
     'platinum', 'pu_event_done', _event_is('cosmic_collapse')),
    ('sg_lucky', 'Unlucky? Lucky!', 'Bad luck, good flying', 'Survive 3 random events in one run.',
     'gold', 'pu_event_done', lambda g, survived, **_: survived >= SURGE['ach']['lucky']),
    ('sg_odds', 'Million-to-One', 'Rarer than rare', 'Meet an Epic or Legendary event.',
     'gold', 'pu_event', lambda g, rarity, **_: rarity in ('epic', 'legendary')),
    ('sg_beyond', 'Beyond Probability', 'Impossible odds', 'Meet a Legendary event.',
     'platinum', 'pu_event', lambda g, rarity, **_: rarity == 'legendary'),
    ('sg_impossible', 'The Impossible Run', 'Meteors. Lightning. Collapse.', 'Survive 4 special events in one run.',
     'platinum', 'pu_event_done', lambda g, ids, **_: all(e in ids for e in SURGE_IMPOSSIBLE_RUN)),
    ('sg_storm', 'Eye of the Storm', 'Survive everything at once', 'Survive The Ultimate Storm.',
     'platinum', 'pu_event_done', _event_is('ultimate_storm')),
])
SURGE_ACH.append(Achievement('sg_observer', 'Secret Observer', '', 'Find the hidden star in the night sky.',
                             'gold', 'pu_easter', None, secret=True, group='SURGE'))
assert len(SURGE_ACH) == 17
ACHIEVEMENTS = tuple(ACHIEVEMENTS) + tuple(WEATHER_ACH) + tuple(SURGE_ACH)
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
                        'best': bool(e.get('best', False)),
                        'mode': e.get('mode') if isinstance(e.get('mode'), str) else MODE_DEFAULT})
        except (KeyError, TypeError, ValueError, AttributeError, OverflowError):
            continue
    counts, kept = {}, []
    for e in out:                                          # up to HISTORY_MAX runs per mode
        counts[e['mode']] = counts.get(e['mode'], 0) + 1
        if counts[e['mode']] <= HISTORY_MAX:
            kept.append(e)
    return kept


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
    def calculate(multiplier, precise, modifier=1):
        """base x combo multiplier x temporary modifier (a power-up), plus the flat precision bonus."""
        bonus = PERFECT_PASS_BONUS if precise else 0
        return PassResult(BASE_PASS_POINTS, multiplier, bonus, precise,
                          BASE_PASS_POINTS * multiplier * modifier + bonus)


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
            image = self._text('+%d' % (result.points - result.bonus), 3, top, bottom)
        else:
            image = f.render('+%d' % (result.points - result.bonus), 2, COMBO_GOLD, outline=DARK).copy()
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
        result = self.scorer.calculate(self.manager.multiplier, precise, self.game.mode.score_modifier())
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
        if not g.mode.ghost_allowed:
            return                                   # Power-Up flights are not recorded or replayed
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
        if not self.settings.notes or not g.mode.ghost_allowed:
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


# ---------------------------------------------------------------------------
# Game modes
#   GameMode      the interface the Game calls. Every hook defaults to "do nothing", which is
#                 exactly what Classic needs: the original code path is the Classic mode.
#   ClassicMode   the original game (its data keeps living in the old save keys)
#   PowerUpMode   collectible abilities (own rules, own statistics, own achievements)
#   ModeManager   registry + the selected mode. A new mode = one subclass + one line below.
# ---------------------------------------------------------------------------
# ---------------------------------------------------------------------------
# Power-Up mode ("Surge") building blocks. Every class here is pure game logic or a small drawing helper;
# the PowerUpMode class below wires them to the Game. Tunables: SURGE / SURGE_RARITY / SURGE_EVENTS above.
#   ProgressionManager  the one place that decides what is switched on (calm -> weather -> power-ups -> events)
#   ShieldManager       the only defensive resource: 0..3 shields, never expire, one spent per absorbed hit
#   CueDirector         throttles sound effects so loud cues never pile up
#   FxPool              a fixed pool of short-lived particles that is recycled (never re-allocated)
#   PipeDirector        spacing / gap / height of every new pipe pair, with a reachability guarantee
# ---------------------------------------------------------------------------
class ProgressionManager:
    """Progressive activation: a run starts calm and systems open one after another.
    Phase 0 calm (sunny, nothing else) -> 1 weather -> 2 power-ups -> 3 random events; inside phase 3 the
    event rarities Rare, Epic and Legendary unlock later. A threshold is reached by seconds OR pipes passed."""
    PHASES = ('calm', 'weather', 'powerups', 'events')

    def __init__(self, cfg=None):
        self.cfg = cfg or SURGE
        self.reset()

    def reset(self):
        self.phase = 0
        self.secs = 0.0
        self.tiers = []              # unlocked rarities beyond Common, in unlock order
        self.fresh = []              # unlocks nobody was told about yet: ('phase', name) / ('tier', name)

    @staticmethod
    def reached(threshold, secs, score):
        return secs >= threshold['secs'] or score >= threshold['score']

    def update(self, dt, score):
        self.secs += dt
        while self.phase < len(self.PHASES) - 1:
            name = self.PHASES[self.phase + 1]
            if not self.reached(self.cfg['phases'][name], self.secs, score):
                break
            self.phase += 1
            self.fresh.append(('phase', name))
        if self.phase >= 3:
            for tier, threshold in self.cfg['tiers'].items():
                if tier in self.tiers:
                    continue
                if not self.reached(threshold, self.secs, score):
                    break                                   # tiers open strictly in order
                self.tiers.append(tier)
                self.fresh.append(('tier', tier))

    weather_on = property(lambda self: self.phase >= 1)
    powerups_on = property(lambda self: self.phase >= 2)
    events_on = property(lambda self: self.phase >= 3)

    def rarities(self):
        """Event rarities that may be rolled right now."""
        return ('common',) + tuple(self.tiers) if self.events_on else ()

    def weather_rarities(self):
        """Weather categories that may come up right now (the weather phase must be open)."""
        table = self.cfg['weather']['unlock']
        allowed = list(table.get('weather', ()))
        if self.events_on:
            allowed += table.get('events', ())
        for tier in self.tiers:
            allowed += table.get(tier, ())
        return tuple(allowed)


class ShieldManager:
    """The only defensive resource of Power-Up mode. Shields stack up to `max`, never run out of time and
    are spent one at a time: a hit costs exactly one shield, no shield means a normal game over."""

    def __init__(self):
        self.max = SURGE['shield']['max']
        self.reset()

    def reset(self):
        self.count = 0
        self.spent_run = 0
        self.gained_run = 0

    def add(self):
        """True if a shield was added, False if the stack is already full."""
        if self.count >= self.max:
            return False
        self.count += 1
        self.gained_run += 1
        return True

    def spend(self):
        if self.count <= 0:
            return False
        self.count -= 1
        self.spent_run += 1
        return True


class CueDirector:
    """Plays the mode's sound cues, but never lets several loud ones stack: a cue is skipped when a more
    important one just played (`mask` seconds) or an equal one played a split second ago (`min_gap`)."""

    def __init__(self, audio):
        self.audio = audio
        self.t = 0.0
        self.last_t = -9.0
        self.last_prio = 0
        self.queue = []                     # [delay, name, priority]

    def reset(self):
        self.queue = []

    def update(self, dt):
        self.t += dt
        if self.queue:
            due = [q for q in self.queue if q[0] - dt <= 0]
            for q in self.queue:
                q[0] -= dt
            self.queue = [q for q in self.queue if q[0] > 0]
            for _, name, prio in due:
                self.play(name, prio)

    def play(self, name, prio=1):
        cfg = SURGE['audio']
        age = self.t - self.last_t
        if age < cfg['mask'] and prio < self.last_prio:
            return False
        if age < cfg['min_gap'] and prio <= self.last_prio:
            return False
        self.audio.play(name)
        self.last_t, self.last_prio = self.t, prio
        return True

    def later(self, delay, name, prio=1):
        if len(self.queue) < 8:
            self.queue.append([delay, name, prio])


class _Fx:
    __slots__ = ('x', 'y', 'vx', 'vy', 'life', 'max', 'kind', 'size', 'color')

    def __init__(self):
        self.x = self.y = self.vx = self.vy = 0.0
        self.life = self.max = 0.0
        self.kind, self.size, self.color = 'spark', 2, WHITE


class FxPool:
    """Rain, wind streaks, sparks and motes for the events. All objects are created once; a dead particle is
    swapped out of the active range and reused. `limit` (<= cap) follows the weather settings and the frame
    rate governor, so a slow PC simply sees fewer particles."""

    def __init__(self, cap):
        self.cap = cap
        self.limit = cap
        self.items = [_Fx() for _ in range(cap)]
        self.n = 0

    def clear(self):
        self.n = 0

    def add(self, kind, x, y, vx, vy, life, size, color):
        if self.n >= self.limit:
            return False
        p = self.items[self.n]
        p.x, p.y, p.vx, p.vy, p.life, p.max = x, y, vx, vy, life, life
        p.kind, p.size, p.color = kind, size, color
        self.n += 1
        return True

    def update(self, dt, width, height, floor):
        items, i = self.items, 0
        while i < self.n:
            p = items[i]
            p.life -= dt
            p.x += p.vx * dt
            p.y += p.vy * dt
            dead = p.life <= 0 or p.x < -80 or p.x > width + 80 or p.y < -80
            if not dead and p.y >= floor and p.kind in ('rain', 'streak'):
                if p.kind == 'rain':                          # a raindrop hits the ground: a tiny splash
                    p.kind, p.y, p.vx, p.vy = 'splash', floor, p.vx * 0.2, -90.0
                    p.life = p.max = 0.16
                    p.size = 3
                else:
                    dead = True
            elif not dead and p.kind == 'splash':
                p.vy += 700 * dt
                if p.y > floor:
                    dead = True
            elif not dead and p.y > height + 40:
                dead = True
            if dead:
                self.n -= 1
                items[i], items[self.n] = items[self.n], items[i]
                continue
            i += 1

    def draw(self, surface, kinds=None):
        fill, line, items = surface.fill, pygame.draw.line, self.items
        for i in range(self.n):
            p = items[i]
            if kinds is not None and p.kind not in kinds:
                continue
            frac = p.life / p.max
            kind = p.kind
            if kind == 'rain':
                line(surface, p.color, (p.x, p.y), (p.x - p.vx * 0.022, p.y - p.vy * 0.022), 1)
            elif kind == 'streak':
                length = p.size * (0.35 + 0.65 * min(1.0, frac * 3))
                dx = length if p.vx > 0 else -length
                line(surface, p.color, (p.x, p.y), (p.x - dx, p.y), 1)
            elif kind == 'splash':
                fill(p.color, (int(p.x), int(p.y), 2, 2))
            elif kind == 'glow':                               # a soft drifting light
                s = 3 if frac > 0.25 else 2
                fill(p.color, (int(p.x) - 1, int(p.y) - 1, s, s))
                if frac > 0.5 and int(p.x + p.y) % 3 == 0:
                    fill(WHITE, (int(p.x), int(p.y), 1, 1))
            else:                                              # 'spark', 'dust'
                s = max(2, int(p.size * (0.4 + 0.6 * frac)))
                fill(p.color, (int(p.x) - s // 2, int(p.y) - s // 2, s, s))


class PipeDirector:
    """Decides spacing, gap size and gap height of every new pipe pair for Power-Up mode.

    Variety: four spacing levels (relaxed / steady / brisk / tight) are mixed by stage; the gap shrinks with the
    score and varies a little from pair to pair.
    Fairness: the vertical position of a new gap is limited by a reachability model. From the clearance left
    after the previous pair, the time the bird has to reach the next one (spacing, speed, reaction time) and how
    fast it can climb or fall, we compute the window the next gap may lie in. The window always contains the
    previous gap's height, so a passable path exists for every spacing and every gap size. Narrow gaps never come
    with tight spacing, and no more than `max_tight_run` narrow gaps come in a row."""

    def __init__(self, game, rng):
        self.game = game
        self.rng = rng
        self.reset()

    def reset(self):
        self.plan = None                    # the plan for the NEXT pair, computed once and kept until it is built
        self.plan_for = None
        self.levels = []                    # spacing levels of the last pairs
        self.tight_run = 0
        self.sequence = None                # a special obstacle sequence in progress (see start_sequence)
        self.made = 0

    # -- special sequences (Cosmic Collapse, Reality Distortion) ---------------------------------
    def start_sequence(self, name):
        self.sequence = {'name': name, 'step': 0, 'left': SURGE['sequences'][name]}

    def stop_sequence(self):
        self.sequence = None

    def _sequence_step(self):
        seq = self.sequence
        if seq is None:
            return None
        i = seq['step']
        if seq['name'] == 'collapse':       # fast zig-zag between the extremes of what is reachable
            return {'name': 'collapse', 'level': ('tight', 'brisk')[i % 2], 'side': ('up', 'down')[i % 2],
                    'gap': 'min', 'reach': 1.0}
        # distortion: odd, rhythmic staircases: three steps up, three steps down, with breathing space between
        side = ('up', 'up', 'up', 'down', 'down', 'down', 'up', 'down')[i % 8]
        return {'name': 'distortion', 'level': ('steady', 'relaxed')[i % 2], 'side': side, 'gap': 'mid',
                'reach': 0.6}

    # -- planning ---------------------------------------------------------------------------------
    def stage(self, score):
        stage = 0
        for i, start in enumerate(SURGE['pipes']['stage_scores']):
            if score >= start:
                stage = i
        return stage

    def pick_level(self, score):
        cfg = SURGE['pipes']
        order = cfg['level_order']
        weights = list(cfg['stage_weights'][self.stage(score)])
        recent = self.levels[-2:]
        if recent and recent[-1] == 'tight':                 # a tight pair is always followed by breathing space
            weights = [w if lvl in ('relaxed', 'steady') else 0 for w, lvl in zip(weights, order)]
        elif len(recent) == 2 and all(lvl in ('brisk', 'tight') for lvl in recent):
            weights = [w if lvl in ('relaxed', 'steady') else 0 for w, lvl in zip(weights, order)]
        if not any(weights):
            return order[0]
        pick = self.rng.uniform(0, sum(weights))
        for w, lvl in zip(weights, order):
            pick -= w
            if pick <= 0 and w > 0:
                return lvl
        return order[0]

    def pick_gap(self, score, level, step):
        cfg = SURGE['pipes']
        ramp = clamp(score / float(cfg['gap_ramp_score']), 0.0, 1.0)
        gap = lerp(cfg['gap_start'], cfg['gap_end'], ramp)
        gap += self.rng.uniform(-1, 1) * cfg['gap_jitter'] * (0.4 + 0.6 * ramp)
        if step is not None:
            gap = cfg['gap_min'] + (4 if step['gap'] == 'min' else 14)
        if gap <= cfg['gap_tight']:
            self.tight_run += 1
            if self.tight_run > cfg['max_tight_run'] and step is None:
                gap = cfg['gap_tight'] + self.rng.uniform(6, 18)
                self.tight_run = 0
        else:
            self.tight_run = 0
        if level in ('brisk', 'tight'):                      # close pipes always get a comfortable gap
            gap = max(gap, cfg['gap_comfort'] - (10 if step is not None else 0))
        return int(clamp(round(gap), cfg['gap_min'], cfg['gap_max']))

    def window(self, previous, gap, spacing, speed, amp, shrink):
        """(lowest, highest) gap_top that is reachable from `previous` (see the class docstring)."""
        g, cfg = self.game, SURGE['pipes']
        play_h = g.disp.ground_y
        low = max(GAP_TOP_ABS_MIN, int(play_h * GAP_TOP_MIN_RATIO))
        high = play_h - gap - GAP_BOTTOM_MARGIN
        bird_h = g.assets.skins[g.skin_index].height
        c_prev = previous.base_top + previous.gap / 2.0
        travel = max(0.0, (spacing - g.assets.pipe_w) / speed - cfg['reaction'])
        slack = cfg['margin'] + amp
        free = (max(0.0, (previous.gap - bird_h) / 2.0 - slack) + max(0.0, (gap - bird_h) / 2.0 - slack))
        up = free + cfg['climb'] * travel
        down = free + min(0.5 * cfg['fall'] * GRAVITY * travel * travel, TERMINAL_SPEED * 0.6 * travel)
        up, down = min(up, MAX_GAP_SHIFT) * shrink, min(down, MAX_GAP_SHIFT) * shrink
        lo = int(math.ceil(c_prev - up - gap / 2.0))
        hi = int(math.floor(c_prev + down - gap / 2.0))
        lo, hi = max(lo, low), min(hi, high)
        if lo > hi:                                          # the previous gap sits at an edge: stay as close as possible
            top = int(clamp(c_prev - gap / 2.0, low, max(low, high)))
            return top, top
        return lo, hi

    def build(self, previous):
        g, cfg = self.game, SURGE['pipes']
        score = g.score
        step = self._sequence_step()
        factor = g.speed_factor()
        base, speed = PIPE_SPACING * factor, SCROLL_SPEED * factor
        if previous is None:                                 # the very first pair: calm, standard gap, free height
            gap = self.pick_gap(0, 'relaxed', None)
            play_h = g.disp.ground_y
            low = int(play_h * GAP_TOP_MIN_RATIO)
            top = self.rng.randint(low, max(low, play_h - gap - GAP_BOTTOM_MARGIN))
            return {'spacing': None, 'gap': gap, 'top': top, 'level': 'relaxed', 'seq': None}
        level = step['level'] if step else self.pick_level(score)
        lo_mult, hi_mult = cfg['levels'][level]
        spacing = base * self.rng.uniform(lo_mult, hi_mult)
        spacing = clamp(spacing, base * cfg['spacing_floor'], base * cfg['spacing_ceiling'])
        gap = self.pick_gap(score, level, step)
        amp = MOVING_PIPE_AMPLITUDE if score >= MOVING_PIPES_FROM - 2 else 0
        shrink = 0.7 if (gap <= cfg['gap_tight'] and level in ('brisk', 'tight')) else 1.0
        lo, hi = self.window(previous, gap, spacing, speed, amp, shrink)
        if step is not None:                                 # scripted sequence: move a share of the way to the extreme
            reach, prev_top = step['reach'], previous.base_top
            if step['side'] == 'down':
                top = prev_top + reach * (hi - prev_top)
            else:
                top = prev_top - reach * (prev_top - lo)
            top = int(round(clamp(top, lo, hi)))
        else:
            top = self.rng.randint(lo, hi)
        return {'spacing': spacing, 'gap': gap, 'top': int(top), 'level': level,
                'seq': step['name'] if step else None}

    def plan_after(self, previous):
        """The plan for the pair that follows `previous` (None = the first pair). Computed once, then kept
        until pair_built() - the Game asks again every frame while it waits for room on the right."""
        key = id(previous) if previous is not None else 0
        if self.plan is None or self.plan_for != key:
            self.plan, self.plan_for = self.build(previous), key
        return self.plan

    def pair_built(self, pair):
        plan = self.plan
        self.plan = None
        self.made += 1
        if plan is None:
            return
        self.levels = (self.levels + [plan['level']])[-4:]
        pair.surge_seq = plan['seq']
        if plan['seq'] and self.sequence is not None:
            self.sequence['step'] += 1
            self.sequence['left'] -= 1
            if self.sequence['left'] <= 0:
                self.sequence = None


# ---------------------------------------------------------------------------
# Event effects. One small class per kind of effect; an event (SURGE_EVENTS) is a list of them, which is how
# "The Ultimate Storm" combines several. An effect gets `k`, the event's fade envelope (0..1), every frame, and
# may offer: a sideways push, a vertical shake, a gravity factor, and drawing at four depths:
#   draw_sky     behind the pipes (so obstacles stay crisp)     draw_mid     over the pipes, under the bird
#   draw_front   over everything in the world                    draw_screen  over the finished picture
# ---------------------------------------------------------------------------
def _smooth01(x):
    x = clamp(x, 0.0, 1.0)
    return x * x * (3 - 2 * x)


class SurgeEffect:
    name = 'effect'

    def __init__(self, mode, opts):
        self.mode, self.game, self.opts = mode, mode.game, opts
        self.rng = mode.rng
        self.k = 0.0
        self.t = 0.0
        self.ending = False                     # the event is fading out: no new hazards, only fade

    def update(self, dt, k, sdt):
        self.k = k
        self.t += dt

    def bird_dx(self):
        return 0.0

    def bird_ay(self):
        return 0.0

    def gravity(self):
        return 1.0

    def shake(self):
        return 0.0

    def ambience(self):
        return {}

    def draw_sky(self, surface):
        pass

    def draw_mid(self, surface):
        pass

    def draw_front(self, surface):
        pass

    def draw_screen(self, surface):
        pass

    def label(self):
        return None


def _chevron(color, size=11):
    """A '>' chevron sprite (pointing right); flip it for the other direction."""
    s = pygame.Surface((size + 4, size * 2 + 4), pygame.SRCALPHA)
    pts = [(2, 2), (size + 1, size + 2), (2, size * 2 + 2)]
    pygame.draw.lines(s, DARK, False, pts, 5)
    pygame.draw.lines(s, color, False, pts, 3)
    return s


class WindEffect(SurgeEffect):
    """Strong Wind / Crosswind. The bird is pushed sideways by a bounded, smoothly changing amount (it always
    stays inside the window and the push never changes how high the gap is), with streaks and arrows that
    show the direction. With `flips` the direction reverses now and then, announced by flashing arrows."""
    name = 'wind'

    def __init__(self, mode, opts):
        super().__init__(mode, opts)
        self.dir = self.rng.choice((-1, 1))
        self.flips = opts.get('flips')
        self.next_flip = self.rng.uniform(*self.flips) if self.flips else None
        self.push = 0.0
        self.acc = 0.0
        self.sprites = {}

    def update(self, dt, k, sdt):
        super().update(dt, k, sdt)
        if self.flips and k >= 1.0 and not self.ending:
            self.next_flip -= dt
            if self.next_flip <= 0:
                self.dir = -self.dir
                self.next_flip = self.rng.uniform(*self.flips)
        gust = 0.8 + 0.2 * math.sin(self.t * 1.7)
        target = self.dir * self.opts['push'] * k * gust
        self.push += (target - self.push) * min(1.0, dt * 2.4)
        g, fx = self.game, self.mode.fx
        self.acc = min(4.0, self.acc + 30.0 * k * dt)
        while self.acc >= 1.0:
            self.acc -= 1.0
            vx = self.dir * self.rng.uniform(520, 760)
            x = -30.0 if self.dir > 0 else g.disp.width + 30.0
            fx.add('streak', x, self.rng.uniform(10, max(20, g.disp.ground_y - 8)), vx, 0.0,
                   (g.disp.width + 70) / abs(vx), self.rng.uniform(14, 36),
                   self.rng.choice(((255, 255, 255), (226, 238, 252), (206, 222, 244))))

    def bird_dx(self):
        return self.push

    def ambience(self):
        return {'wind': 0.45 * self.k}

    def label(self):
        return 'WIND RIGHT' if self.dir > 0 else 'WIND LEFT'

    def _sprite(self, color, flip):
        key = (color, flip)
        s = self.sprites.get(key)
        if s is None:
            s = _chevron(color)
            s = pygame.transform.flip(s, True, False) if flip else s
            self.sprites[key] = s
        return s

    def draw_front(self, surface):
        if self.k < 0.05:
            return
        g = self.game
        soon = self.flips and self.next_flip is not None and self.next_flip < 1.2 and not self.ending
        color = (255, 170, 70) if (soon and int(self.t * 8) % 2 == 0) else (255, 255, 255)
        y = int(g.disp.ground_y * 0.5)
        move = (self.t * 40) % 16
        for side_x in (14, g.disp.width - 14 - 44):
            for i in range(3):
                spr = self._sprite(color, self.dir < 0)
                x = side_x + i * 14 + (move if self.dir > 0 else -move)
                spr.set_alpha(int(150 * self.k * (1 - abs(i - 1) * 0.25)))
                surface.blit(spr, (x, y - spr.get_height() // 2))


class FogEffect(SurgeEffect):
    """Sudden Fog: drifting banks of mist fade in and out. Alpha is capped (opts['alpha']) so the pipes stay clearly
    visible; the mist is drawn once into a tile that just scrolls."""
    name = 'fog'

    def __init__(self, mode, opts):
        super().__init__(mode, opts)
        self.tile = None
        self.key = None

    def _build(self):
        g = self.game
        w, h = max(g.disp.width, 480), max(40, g.disp.ground_y)
        tile = pygame.Surface((w, h), pygame.SRCALPHA)
        tile.fill((214, 220, 230, int(self.opts['alpha'] * 0.28)))
        rng = random.Random(21)
        for _ in range(16):
            cx, cy = rng.uniform(0, w), rng.uniform(h * 0.1, h * 0.95)
            rx, ry = rng.uniform(70, 150), rng.uniform(30, 70)
            for step in range(6, 0, -1):
                k = step / 6.0
                a = int(self.opts['alpha'] * 0.2 * (1.0 - k) + 4)
                for ox in (-w, 0, w):                      # wrap, so the tile repeats seamlessly
                    pygame.draw.ellipse(tile, (222, 228, 238, a),
                                        (cx + ox - rx * k, cy - ry * k, rx * 2 * k, ry * 2 * k))
        self.tile, self.key = tile, (g.disp.width, g.disp.ground_y)

    def label(self):
        return 'LOW VISIBILITY'

    def draw_mid(self, surface):
        if self.k < 0.02:
            return
        g = self.game
        if self.tile is None or self.key != (g.disp.width, g.disp.ground_y):
            self._build()
        tile = self.tile
        tile.set_alpha(int(255 * _smooth01(self.k)))
        tw = tile.get_width()
        x = -int((self.t * 26) % tw)
        while x < g.disp.width:
            surface.blit(tile, (x, 0))
            x += tw


class TurbulenceEffect(SurgeEffect):
    """Turbulence: small, smooth up-and-down air pockets and a faint tremor. Entirely deterministic in shape (two
    slow sine waves) and bounded, so the controls stay predictable and the bird is never thrown around."""
    name = 'turbulence'

    def __init__(self, mode, opts):
        super().__init__(mode, opts)
        self.p1, self.p2 = self.rng.uniform(0, 6.28), self.rng.uniform(0, 6.28)
        self.acc = 0.0

    def bird_ay(self):
        wave = 0.6 * math.sin(self.t * 7.3 + self.p1) + 0.4 * math.sin(self.t * 11.9 + self.p2)
        return self.opts['accel'] * self.k * wave

    def shake(self):
        return self.opts['jitter'] * self.k

    def label(self):
        return 'ROUGH AIR'

    def update(self, dt, k, sdt):
        super().update(dt, k, sdt)
        g, fx = self.game, self.mode.fx
        self.acc = min(3.0, self.acc + 12.0 * k * dt)
        while self.acc >= 1.0:
            self.acc -= 1.0
            fx.add('dust', g.disp.width + 10, self.rng.uniform(20, max(30, g.disp.ground_y - 10)),
                   -self.rng.uniform(260, 420), self.rng.uniform(-40, 40), 1.6, 3, (236, 232, 214))


class Meteor:
    __slots__ = ('x', 'y', 'vx', 'vy', 'r', 'trail', 'age', 'alive', 'tick')

    def __init__(self):
        self.trail = []
        self.alive = False
        self.x = self.y = self.vx = self.vy = self.r = self.age = self.tick = 0.0


class MeteorField:
    """All meteors of Power-Up mode (owned by the mode, so they finish their flight when an event fades out).
    A meteor is announced first: a dashed path and a marker show where it will come from for `warn` seconds.
    A hit goes through the shield system like every other hazard."""

    def __init__(self, mode):
        self.mode = mode
        self.game = mode.game
        cfg = SURGE['meteor']
        self.pool = [Meteor() for _ in range(cfg['cap'])]
        self.pending = []                  # [delay, x0, y0, vx, vy, radius]
        self.glows = {}

    def clear(self):
        for m in self.pool:
            m.alive = False
            del m.trail[:]
        self.pending = []

    def alive_count(self):
        return sum(1 for m in self.pool if m.alive) + len(self.pending)

    def launch(self, tx, ty, delay=0.0, aimed=False):
        """Schedule a meteor that will pass through the point (tx, ty)."""
        cfg, g, rng = SURGE['meteor'], self.game, self.mode.rng
        if self.alive_count() >= cfg['cap']:
            return False
        angle = math.radians(rng.uniform(*cfg['angle']))
        speed = rng.uniform(*cfg['speed'])
        vx, vy = -speed * math.sin(angle), speed * math.cos(angle)
        sx = clamp(tx + math.tan(angle) * (ty + 24), 40, g.disp.width - 10)
        self.pending.append([cfg['warn'] + delay, sx, -24.0, vx, vy, rng.uniform(*cfg['radius'])])
        return True

    def launch_random(self, delay=0.0):
        cfg, g, rng = SURGE['meteor'], self.game, self.mode.rng
        bird = g.bird
        if rng.random() < cfg['aimed']:                    # aimed at where the bird is NOW: a full warning to move
            tx, ty = bird.center[0] + rng.uniform(0, 30), bird.center[1] + rng.uniform(-30, 30)
        else:
            tx = rng.uniform(bird.x - 40, g.disp.width * 0.85)
            ty = rng.uniform(70, max(100, g.disp.ground_y - 60))
        return self.launch(tx, ty, delay)

    def update(self, dt):
        if not self.pending and not any(m.alive for m in self.pool):
            return
        g, cfg = self.game, SURGE['meteor']
        for entry in self.pending:
            entry[0] -= dt
        due = [e for e in self.pending if e[0] <= 0]
        if due:
            self.pending = [e for e in self.pending if e[0] > 0]
            for _, x, y, vx, vy, r in due:
                m = next((m for m in self.pool if not m.alive), None)
                if m is not None:
                    m.x, m.y, m.vx, m.vy, m.r, m.age, m.tick, m.alive = x, y, vx, vy, r, 0.0, 0.0, True
                    del m.trail[:]
                    self.mode.cue.play('pu_meteor', 1)
        bx, by = g.bird.center
        reach = cfg['bird_radius']
        for m in self.pool:
            if not m.alive:
                continue
            m.x += m.vx * dt
            m.y += m.vy * dt
            m.age += dt
            m.tick += dt
            if m.tick >= 0.02:
                m.tick = 0.0
                m.trail.append((m.x, m.y))
                del m.trail[:-cfg['trail']]
            if m.y + m.r >= g.disp.ground_y:
                self.mode.impact(m.x, g.disp.ground_y - 2, m.r, ground=True)
                m.alive = False
                continue
            if m.x < -60 or m.y > g.disp.height + 40:
                m.alive = False
                continue
            if g.state == 'play' and (m.x - bx) ** 2 + (m.y - by) ** 2 <= (m.r + reach) ** 2:
                m.alive = False
                self.mode.impact(m.x, m.y, m.r, ground=False)
                self.mode.hazard_hit('meteor')
                if g.state != 'play':
                    return

    def glow(self, radius):
        key = int(radius)
        s = self.glows.get(key)
        if s is None:
            size = key * 4
            s = pygame.Surface((size, size), pygame.SRCALPHA)
            for r in range(key * 2, 0, -1):
                k = 1.0 - r / (key * 2.0)
                pygame.draw.circle(s, (255, 150, 60, int(150 * k * k)), (size // 2, size // 2), r)
            pygame.draw.circle(s, (255, 214, 130, 255), (size // 2, size // 2), max(2, key - 1))
            pygame.draw.circle(s, (255, 255, 230, 255), (size // 2, size // 2), max(1, key // 2))
            self.glows[key] = s
        return s

    def draw_warnings(self, surface):
        g = self.game
        for delay, x, y, vx, vy, r in self.pending:
            if delay > SURGE['meteor']['warn']:
                continue                                    # staggered launches wait silently
            pulse = 0.5 + 0.5 * math.sin(self.mode.t * 14)
            color = (255, int(150 + 80 * pulse), 70)
            length = math.hypot(vx, vy)
            ux, uy = vx / length, vy / length
            top = g.disp.ground_y
            n = int(min(top / max(uy, 0.2), 700) / 18)
            for i in range(n):                              # a dashed trajectory
                a, b = i * 18.0, i * 18.0 + 8.0
                if a * uy > top:
                    break
                pygame.draw.line(surface, color, (x + ux * a, y + uy * a), (x + ux * b, y + uy * b), 1)
            mx, my = int(clamp(x, 8, g.disp.width - 8)), 10
            pygame.draw.polygon(surface, DARK, [(mx - 8, my - 4), (mx + 8, my - 4), (mx, my + 10)])
            pygame.draw.polygon(surface, color, [(mx - 6, my - 2), (mx + 6, my - 2), (mx, my + 7)])

    def draw(self, surface):
        for m in self.pool:
            if not m.alive:
                continue
            n = len(m.trail)
            for i, (tx, ty) in enumerate(m.trail):          # fading trail, oldest first
                k = (i + 1) / float(n + 1)
                r = max(2, int(m.r * (0.25 + 0.6 * k)))
                pygame.draw.circle(surface, (255, int(110 + 90 * k), int(40 + 40 * k)), (int(tx), int(ty)), r)
            glow = self.glow(m.r)
            surface.blit(glow, glow.get_rect(center=(int(m.x), int(m.y))))


class MeteorEffect(SurgeEffect):
    """Meteor Shower / Double Meteor Shower / part of the Ultimate Storm: schedules meteors into the MeteorField.
    Single meteors arrive at random intervals; with `waves` a few at a time, each wave followed by a calm."""
    name = 'meteor'

    def __init__(self, mode, opts):
        super().__init__(mode, opts)
        self.timer = 0.4
        self.waves = opts.get('waves', False)

    def update(self, dt, k, sdt):
        super().update(dt, k, sdt)
        if self.ending or k < 0.5:
            return
        self.timer -= sdt
        if self.timer > 0:
            return
        field, rng, cfg = self.mode.meteors, self.rng, self.opts
        if self.waves:
            count = rng.randint(*cfg['per_wave'])
            lanes = self._lanes(count)
            for i, (tx, ty) in enumerate(lanes):
                field.launch(tx, ty, delay=i * 0.32)
            self.timer = rng.uniform(*cfg['wave_gap'])
        else:
            if field.alive_count() < cfg['max']:
                field.launch_random()
            self.timer = rng.uniform(*cfg['interval'])

    def _lanes(self, count):
        """Targets for one wave, spread so that there is always room between them."""
        g, rng = self.game, self.rng
        span = g.disp.width * 0.85 - (g.bird.x - 40)
        slot = span / float(count)
        out = []
        for i in range(count):
            tx = g.bird.x - 40 + slot * (i + rng.uniform(0.2, 0.8))
            ty = rng.uniform(80, max(110, g.disp.ground_y - 70))
            out.append((tx, ty))
        rng.shuffle(out)
        return out

    def label(self):
        return 'METEORS'


class LightningEffect(SurgeEffect):
    """Lightning Storm: flashes and bolts drawn BEHIND the pipes (the sky lights up, the obstacles stay dark and
    readable), thunder a moment later."""
    name = 'lightning'

    def __init__(self, mode, opts):
        super().__init__(mode, opts)
        self.next = self.rng.uniform(0.8, 1.6)
        self.flash = 0.0
        self.bolt = None
        self.bolt_t = 0.0

    def update(self, dt, k, sdt):
        super().update(dt, k, sdt)
        self.flash = max(0.0, self.flash - dt)
        self.bolt_t = max(0.0, self.bolt_t - dt)
        if self.ending or k < 0.6:
            return
        self.next -= dt
        if self.next <= 0:
            self.next = self.rng.uniform(*self.opts['gap'])
            self.strike()

    def strike(self):
        g, rng = self.game, self.rng
        x, y = rng.uniform(40, g.disp.width - 40), -10.0
        pts = [(x, y)]
        end = rng.uniform(g.disp.ground_y * 0.55, g.disp.ground_y)
        while y < end:
            y += rng.uniform(26, 54)
            x += rng.uniform(-30, 30)
            pts.append((x, min(y, end)))
        self.bolt, self.bolt_t, self.flash = pts, 0.22, 0.3
        self.mode.cue.later(rng.uniform(0.35, 1.2), 'pu_thunder', 2)

    def label(self):
        return 'LIGHTNING'

    def draw_sky(self, surface):
        if self.flash <= 0:
            return
        env = self.flash / 0.3
        pulse = 0.55 + 0.45 * abs(math.sin(env * 9.0))       # a quick double flicker
        surface.blit(self.game.overlay('surge_flash', (232, 238, 255), 96 * env * pulse), (0, 0))
        if self.bolt and self.bolt_t > 0:
            pygame.draw.lines(surface, (150, 170, 255), False, self.bolt, 5)
            pygame.draw.lines(surface, (250, 252, 255), False, self.bolt, 2)


class RainEffect(SurgeEffect):
    """Heavy Rain: many fast streaks (pooled), ground splashes and a slight haze. The haze is drawn behind the
    pipes so they keep their full contrast."""
    name = 'rain'

    def __init__(self, mode, opts):
        super().__init__(mode, opts)
        self.acc = 0.0

    def update(self, dt, k, sdt):
        super().update(dt, k, sdt)
        g, fx = self.game, self.mode.fx
        self.acc = min(6.0, self.acc + 150.0 * self.opts['density'] * k * dt)
        while self.acc >= 1.0:
            self.acc -= 1.0
            fx.add('rain', self.rng.uniform(-30, g.disp.width + 90), -12.0, -150.0, self.rng.uniform(760, 980),
                   3.0, 1, self.rng.choice(((168, 196, 238), (190, 212, 246), (150, 180, 226))))

    def ambience(self):
        return {'rain': 0.6 * self.k}

    def label(self):
        return 'HEAVY RAIN'

    def draw_sky(self, surface):
        if self.k > 0.02:
            surface.blit(self.game.overlay('surge_haze', (70, 84, 118), 46 * self.k), (0, 0))


class GravityEffect(SurgeEffect):
    """Gravity Disturbance: gravity eases to a lighter or heavier value and back (always smoothly), with arrows
    and drifting lights that show which way things are being pulled."""
    name = 'gravity'

    def __init__(self, mode, opts):
        super().__init__(mode, opts)
        self.light = self.rng.random() < 0.5
        self.target = opts['light'] if self.light else opts['heavy']
        self.acc = 0.0
        self.sprites = {}

    def gravity(self):
        return 1.0 + (self.target - 1.0) * _smooth01(self.k)

    def label(self):
        return 'LOW GRAVITY' if self.light else 'HEAVY GRAVITY'

    def update(self, dt, k, sdt):
        super().update(dt, k, sdt)
        g, fx = self.game, self.mode.fx
        self.acc = min(3.0, self.acc + 10.0 * k * dt)
        while self.acc >= 1.0:
            self.acc -= 1.0
            up = self.light
            fx.add('glow', self.rng.uniform(0, g.disp.width), g.disp.ground_y - 6 if up else 0.0, 0.0,
                   -70.0 if up else 90.0, 2.4, 3,
                   (170, 210, 255) if up else (255, 150, 120))

    def draw_screen(self, surface):
        if self.k > 0.02:
            tint = (110, 170, 255) if self.light else (255, 96, 80)
            surface.blit(self.game.overlay('surge_grav_%d' % self.light, tint, 20 * _smooth01(self.k)), (0, 0))

    def draw_front(self, surface):
        if self.k < 0.05:
            return
        g = self.game
        color = (170, 214, 255) if self.light else (255, 160, 130)
        y0 = int(g.disp.ground_y * 0.5)
        move = (self.t * 36) % 18
        for side_x in (22, g.disp.width - 22):
            for i in range(3):
                dy = (-move if self.light else move) + (i - 1) * 18
                y = y0 + dy
                d = -1 if self.light else 1
                pts = [(side_x - 8, y - 5 * d), (side_x, y + 5 * d), (side_x + 8, y - 5 * d)]
                pygame.draw.lines(surface, DARK, False, pts, 5)
                pygame.draw.lines(surface, color, False, pts, 3)


class DarkSkyEffect(SurgeEffect):
    """Dark Sky: the sky (not the pipes, not the ground) goes dark; a few stars and drifting lights glow.
    Also used as a mood layer by the Lightning Storm and the Ultimate Storm."""
    name = 'dark'

    def __init__(self, mode, opts):
        super().__init__(mode, opts)
        rng = random.Random(33)
        self.stars = [(rng.uniform(0, 1), rng.uniform(0.04, 0.8), rng.uniform(0, 6.28)) for _ in range(22)]
        self.acc = 0.0

    def label(self):
        return 'DARK SKY'

    def update(self, dt, k, sdt):
        super().update(dt, k, sdt)
        if self.opts.get('glow'):
            g, fx = self.game, self.mode.fx
            self.acc = min(2.0, self.acc + 5.0 * k * dt)
            while self.acc >= 1.0:
                self.acc -= 1.0
                fx.add('glow', self.rng.uniform(0, g.disp.width), self.rng.uniform(40, g.disp.ground_y - 30),
                       self.rng.uniform(-14, 14), self.rng.uniform(-18, 6), 3.2, 3,
                       self.rng.choice(((130, 230, 255), (255, 170, 240), (255, 238, 150))))

    def draw_sky(self, surface):
        if self.k <= 0.01:
            return
        g = self.game
        surface.blit(g.overlay('surge_dark', (6, 8, 30), self.opts['alpha'] * _smooth01(self.k)), (0, 0))
        if self.opts.get('glow'):
            for fx, fy, ph in self.stars:
                a = 0.5 + 0.5 * math.sin(self.t * 2.2 + ph)
                if a > 0.25:
                    x, y = int(fx * g.disp.width), int(fy * g.disp.ground_y)
                    c = int(120 + 135 * a * self.k)
                    surface.fill((c, c, 255), (x, y, 2, 2))
                    if a > 0.8:
                        surface.fill((c, c, 255), (x - 2, y, 6, 1))
                        surface.fill((c, c, 255), (x, y - 2, 1, 6))


class CosmicEffect(SurgeEffect):
    """Cosmic Collapse: a violet sky of dense stars and nebula, rings contracting towards the centre, dust spiralling
    in. The matching obstacle sequence is started by the event manager."""
    name = 'cosmic'

    def __init__(self, mode, opts):
        super().__init__(mode, opts)
        rng = random.Random(55)
        self.stars = [(rng.uniform(0, 1), rng.uniform(0, 0.92), rng.uniform(0, 6.28), rng.randrange(3))
                      for _ in range(60)]
        self.acc = 0.0
        self.vignette = None
        self.vkey = None
        self.nebula = None

    def label(self):
        return 'COSMIC COLLAPSE'

    def update(self, dt, k, sdt):
        super().update(dt, k, sdt)
        g, fx = self.game, self.mode.fx
        self.acc = min(3.0, self.acc + 26.0 * k * dt)
        cx, cy = g.disp.width / 2.0, g.disp.ground_y / 2.0
        while self.acc >= 1.0:
            self.acc -= 1.0
            ang = self.rng.uniform(0, math.tau)
            dist = self.rng.uniform(g.disp.width * 0.6, g.disp.width * 0.9)
            x, y = cx + math.cos(ang) * dist, cy + math.sin(ang) * dist * 0.8
            speed = self.rng.uniform(120, 220)
            fx.add('spark', x, y, -math.cos(ang) * speed - math.sin(ang) * 40, -math.sin(ang) * speed * 0.8,
                   dist / speed, self.rng.choice((3, 4, 5)),
                   self.rng.choice(((196, 140, 255), (255, 150, 230), (130, 226, 255))))

    def _build(self):
        g = self.game
        w, h = g.disp.width, g.disp.height
        small = pygame.Surface((32, 48), pygame.SRCALPHA)      # a tiny radial gradient, smoothly scaled up
        for y in range(48):
            for x in range(32):
                d = math.hypot((x + 0.5) / 16.0 - 1.0, (y + 0.5) / 24.0 - 1.0) / 1.25
                a = int(175 * max(0.0, (d - 0.5) / 0.5) ** 2)
                small.set_at((x, y), (48, 8, 80, min(a, 190)))
        v = pygame.transform.smoothscale(small, (w, h))
        self.vignette, self.vkey = v, (w, h)
        nb = pygame.Surface((300, 300), pygame.SRCALPHA)
        for r in range(150, 0, -2):
            k = 1.0 - r / 150.0
            pygame.draw.circle(nb, (150, 60, 220, int(70 * k * k)), (150, 150), r)
        self.nebula = nb

    def draw_sky(self, surface):
        if self.k <= 0.01:
            return
        g = self.game
        k = _smooth01(self.k)
        if self.nebula is None:
            self._build()
        surface.blit(g.overlay('surge_cosmic', (22, 6, 52), 150 * k), (0, 0))
        self.nebula.set_alpha(int(255 * k))
        for i in range(2):
            ox = (g.disp.width * (0.3 + 0.4 * i) + math.sin(self.t * 0.4 + i * 2) * 40)
            surface.blit(self.nebula, (int(ox) - 150, int(g.disp.ground_y * (0.3 + 0.25 * i)) - 150))
        for fx, fy, ph, tone in self.stars:
            a = 0.5 + 0.5 * math.sin(self.t * 2.6 + ph)
            c = int((120 + 135 * a) * k)
            col = ((c, c, 255), (255, c, 255), (c, 255, 255))[tone]
            surface.fill(col, (int(fx * g.disp.width), int(fy * g.disp.ground_y), 2, 2))
        cx, cy = g.disp.width // 2, int(g.disp.ground_y * 0.5)
        for i in range(3):                                   # rings collapsing inwards
            phase = ((self.t * 0.45) + i / 3.0) % 1.0
            r = int((1.0 - phase) * g.disp.width * 0.62)
            if r > 6:
                c = (int(190 * k), int(110 * k), int(255 * k))
                pygame.draw.circle(surface, c, (cx, cy), r, 2)

    def draw_screen(self, surface):
        if self.k <= 0.02:
            return
        g = self.game
        if self.vignette is None or self.vkey != (g.disp.width, g.disp.height):
            self._build()
        self.vignette.set_alpha(int(255 * _smooth01(self.k) * (0.8 + 0.2 * math.sin(self.t * 3.0))))
        surface.blit(self.vignette, (0, 0))


class DistortEffect(SurgeEffect):
    """Reality Distortion: the picture ripples (bands of the finished frame are shifted sideways) and takes on a
    faint teal-violet tint. The amplitude is small and eases in and out, so obstacles stay readable."""
    name = 'distort'

    def __init__(self, mode, opts):
        super().__init__(mode, opts)
        self.buf = None

    def label(self):
        return 'REALITY BENDS'

    def draw_screen(self, surface):
        if self.k <= 0.03:
            return
        w, h = surface.get_size()
        if self.buf is None or self.buf.get_size() != (w, h):
            self.buf = pygame.Surface((w, h)).convert()
        buf = self.buf
        buf.blit(surface, (0, 0))
        amp = 9.0 * _smooth01(self.k)
        t = self.t
        blit = surface.blit
        for y in range(0, h, 6):
            dx = int(math.sin(y * 0.05 + t * 3.3) * amp + math.sin(y * 0.021 - t * 1.7) * amp * 0.5)
            if dx:
                blit(buf, (dx, y), (0, y, w, 6))
        tint = (150, 120, 255) if int(t * 0.5) % 2 == 0 else (90, 230, 220)
        surface.blit(self.game.overlay('surge_distort_%d' % (int(t * 0.5) % 2), tint, 18 * _smooth01(self.k)), (0, 0))


EFFECT_CLASSES = {'wind': WindEffect, 'fog': FogEffect, 'turbulence': TurbulenceEffect, 'meteor': MeteorEffect,
                  'lightning': LightningEffect, 'rain': RainEffect, 'gravity': GravityEffect, 'dark': DarkSkyEffect,
                  'cosmic': CosmicEffect, 'distort': DistortEffect}


class SurgeEvent:
    """One running random event: warning -> active (fading in) -> fading out. `k` is the envelope (0..1) its
    effects use. An event ends after its duration, or - for the obstacle-sequence events - once the whole
    sequence has been flown (the duration is then only a safety timeout)."""

    def __init__(self, mode, eid, first):
        sc = SURGE['scheduler']
        self.mode, self.id, self.first = mode, eid, first
        self.cfg = SURGE_EVENTS[eid]
        self.rarity = self.cfg['rarity']
        self.warn, self.fade_in, self.fade_out = sc['warn'], sc['fade_in'], sc['fade_out']
        self.duration = mode.rng.uniform(*self.cfg['dur']) * sc['duration_scale']
        self.effects = [EFFECT_CLASSES[name](mode, dict(opts)) for name, opts in self.cfg['effects']]
        self.sequence = self.cfg.get('sequence')
        self.seq_pairs = []
        self.state = 'warn'
        self.age = 0.0
        self.fade_t = 0.0
        self.k = 0.0
        self.survived = False

    def sequence_done(self):
        director = self.mode.director
        return bool(self.seq_pairs) and director.sequence is None and all(p.scored for p in self.seq_pairs)

    def update(self, dt, sdt):
        self.age += dt
        if self.state == 'warn':
            if self.age >= self.warn:
                self.state = 'active'
                if self.sequence:
                    self.mode.director.start_sequence(self.sequence)
        if self.state == 'active':
            live = self.age - self.warn
            self.k = clamp(live / self.fade_in, 0.0, 1.0)
            if live >= self.duration or (self.sequence and self.sequence_done()):
                self.state = 'fade'
                self.fade_t = 0.0
                for effect in self.effects:
                    effect.ending = True
        elif self.state == 'fade':
            self.fade_t += dt
            self.k = clamp(1.0 - self.fade_t / self.fade_out, 0.0, 1.0)
        for effect in self.effects:
            effect.update(dt, self.k, sdt)
        return self.state == 'fade' and self.fade_t >= self.fade_out        # True = finished


class RandomEventManager:
    """Chooses and runs the random events. An event is only rolled when ALL of this holds: the events phase is
    open; no other event is running (events never overlap); the quiet time after the last event is over; the
    weather is not in the middle of a change; and, for Rare or higher, the major-event gap has passed, the
    player is not recovering from a hit, the rarity is unlocked and its per-run limit is not used up. A chosen
    event must also be past its own cooldown, past its minimum score and not clash with the current weather."""

    def __init__(self, mode):
        self.mode = mode
        self.rng = mode.rng
        self.reset()

    def reset(self):
        sc = SURGE['scheduler']
        self.event = None
        self.rest = sc['first_delay']
        self.check = 0.0
        self.since_major = sc['major_gap']
        self.cool = {}
        self.last = None
        self.legend_run = 0
        self.survived_run = []
        self.banner_t = 99.0
        self.banner_event = None

    def busy(self):
        return self.event is not None

    # -- choosing ----------------------------------------------------------------------------------
    def candidates(self, rarity):
        g = self.mode.game
        weather = g.weather.manager.display_id
        out = []
        for eid, cfg in SURGE_EVENTS.items():
            if (cfg['rarity'] != rarity or self.cool.get(eid, 0.0) > 0 or eid == self.last
                    or g.score < cfg['min_score'] or weather in cfg['avoid']):
                continue
            out.append(eid)
        return out

    def choose(self):
        sc, mode = SURGE['scheduler'], self.mode
        major_ok = self.since_major >= sc['major_gap'] and mode.grace_t <= 0
        pool = {}
        for rarity in mode.prog.rarities():
            if rarity != 'common' and not major_ok:
                continue
            if rarity == 'legendary' and self.legend_run >= sc['legendary_per_run']:
                continue
            found = self.candidates(rarity)
            if found:
                pool[rarity] = found
        if not pool:
            return None
        total = sum(sc['weights'][r] for r in pool)
        pick = self.rng.uniform(0, total)
        rarity = next(iter(pool))
        for r in pool:
            pick -= sc['weights'][r]
            if pick <= 0:
                rarity = r
                break
        ids = pool[rarity]
        weights = [SURGE_EVENTS[e]['weight'] for e in ids]
        pick = self.rng.uniform(0, sum(weights))
        for eid, w in zip(ids, weights):
            pick -= w
            if pick <= 0:
                return eid
        return ids[-1]

    def start(self, eid):
        mode, g = self.mode, self.mode.game
        seen = mode.data['events']
        first = seen.get(eid, 0) == 0
        seen[eid] = seen.get(eid, 0) + 1
        self.event = SurgeEvent(mode, eid, first)
        self.last = eid
        if self.event.rarity == 'legendary':
            self.legend_run += 1
        self.banner_t, self.banner_event = 0.0, self.event
        cue = {'cosmic_collapse': 'pu_ev_cosmic', 'ultimate_storm': 'pu_ev_storm'}.get(
            eid, SURGE_RARITY[self.event.rarity]['cue'])
        mode.cue.play(cue, 3)
        if first and self.event.rarity != 'common':
            mode.cue.later(0.5, 'pu_discover', 2)
        if self.event.rarity in ('epic', 'legendary'):
            g.flash = max(g.flash, 0.35 if self.event.rarity == 'epic' else 0.6)
        mode.data['stats']['events_total'] = mode.data['stats'].get('events_total', 0) + 1
        g.save.set()
        g.emit('pu_event', id=eid, rarity=self.event.rarity, first=first)

    def finish(self):
        ev = self.event
        self.cool[ev.id] = ev.cfg['cooldown']
        self.rest = SURGE_RARITY[ev.rarity]['rest']
        if ev.rarity != 'common':
            self.since_major = 0.0
        if ev.sequence:
            self.mode.director.stop_sequence()
        self.event = None

    def abort(self):
        """The run is over: drop everything at once."""
        if self.event is not None and self.event.sequence:
            self.mode.director.stop_sequence()
        self.event = None

    # -- per frame ------------------------------------------------------------------------------------
    def update(self, dt, sdt):
        g = self.mode.game
        for eid in list(self.cool):
            self.cool[eid] -= dt
            if self.cool[eid] <= 0:
                del self.cool[eid]
        self.since_major += dt
        if self.event is None:
            self.rest -= dt
            self.check -= dt
            if self.rest <= 0 and self.check <= 0:
                sc = SURGE['scheduler']
                self.check = sc['check_every']
                if (self.rng.random() < sc['chance'] and not g.weather.manager.transitioning
                        and g.state == 'play'):
                    eid = self.choose()
                    if eid:
                        self.start(eid)
            return
        ev = self.event
        was_active = ev.state != 'fade'
        done = ev.update(dt, sdt)
        if was_active and ev.state == 'fade' and g.state == 'play' and not ev.survived:
            ev.survived = True                               # the bird got through it: count it
            self.survived_run.append(ev.id)
            g.emit('pu_event_done', id=ev.id, rarity=ev.rarity, survived=len(self.survived_run),
                   ids=set(self.survived_run))
        if done:
            self.finish()

    def seq_pair(self, pair):
        ev = self.event
        if ev is not None and ev.sequence and getattr(pair, 'surge_seq', None) == ev.sequence:
            ev.seq_pairs.append(pair)

    # -- modifiers the mode applies to the bird -----------------------------------------------------------
    def bird_dx(self):
        return sum(e.bird_dx() for e in self.event.effects) if self.event else 0.0

    def bird_ay(self):
        return sum(e.bird_ay() for e in self.event.effects) if self.event else 0.0

    def gravity(self):
        scale = 1.0
        if self.event:
            for e in self.event.effects:
                scale *= e.gravity()
        return scale

    def shake(self):
        return max((e.shake() for e in self.event.effects), default=0.0) if self.event else 0.0

    def ambience(self):
        out = {}
        if self.event:
            for e in self.event.effects:
                for name, level in e.ambience().items():
                    out[name] = out.get(name, 0.0) + level
        return out

    def label(self):
        if not self.event or self.event.state == 'warn':
            return None
        if len(self.event.effects) > 1:                       # combined events show their own name
            return self.event.cfg['name']
        for e in self.event.effects:
            text = e.label()
            if text:
                return text
        return None

    # -- drawing -------------------------------------------------------------------------------------------
    def draw_sky(self, surface):
        if self.event:
            for e in self.event.effects:
                e.draw_sky(surface)

    def draw_mid(self, surface):
        if self.event:
            for e in self.event.effects:
                e.draw_mid(surface)
        fx = self.mode.fx
        if fx.n:
            fx.draw(surface)

    def draw_front(self, surface):
        if self.event:
            for e in self.event.effects:
                e.draw_front(surface)

    def draw_screen(self, surface):
        if self.event:
            for e in self.event.effects:
                e.draw_screen(surface)

    def draw_banner(self, surface):
        """The announcement: slides in when an event is rolled, stays about three seconds."""
        ev = self.banner_event
        total = SURGE['scheduler']['warn'] + 2.0
        if ev is None or self.banner_t >= total:
            return
        g, f = self.mode.game, self.mode.game.font
        t = self.banner_t
        k = ease_out_back(clamp(t / 0.35, 0, 1)) if t < total - 0.45 else 1.0 - ease_out_cubic((t - total + 0.45) / 0.45)
        fade = clamp(min(t / 0.2, (total - t) / 0.45), 0, 1)
        rar = SURGE_RARITY[ev.rarity]
        color = rar['color']
        width = min(g.disp.width - 28, 300)
        height = 58
        panel = pygame.Surface((width, height), pygame.SRCALPHA)
        pr = panel.get_rect()
        pulse = 0.5 + 0.5 * math.sin(g.ui_t * (7.0 if ev.rarity == 'legendary' else 4.0))
        pygame.draw.rect(panel, (*DARK, 238), pr, border_radius=9)
        pygame.draw.rect(panel, (22, 18, 46, 248), pr.inflate(-4, -4), border_radius=8)
        edge = lerp_color(DARK, color, 0.55 + 0.45 * pulse) if ev.rarity in ('epic', 'legendary') else color
        pygame.draw.rect(panel, edge, pr, 2, border_radius=9)
        head = f.render('%s EVENT' % rar['name'], 1, color, outline=DARK)
        panel.blit(head, head.get_rect(midtop=(width // 2, 6)))
        if ev.first:
            tag = f.render('NEW!', 1, (255, 236, 160), outline=DARK)
            panel.blit(tag, tag.get_rect(topright=(width - 8, 6)))
        grad = (WHITE, lerp_color(WHITE, color, 0.75)) if ev.rarity != 'legendary' else ((255, 250, 200), (255, 150, 60))
        name = g.fit_text(ev.cfg['name'], width - 16, 2, gradient=grad, outline=DARK)
        panel.blit(name, name.get_rect(midtop=(width // 2, 19)))
        hint = f.render(ev.cfg['hint'], 1, (214, 208, 236))
        if hint.get_width() > width - 12:
            hint = hint.subsurface((0, 0, width - 12, hint.get_height()))
        panel.blit(hint, hint.get_rect(midbottom=(width // 2, height - 5)))
        if ev.rarity in ('epic', 'legendary'):
            for i in range(6):
                a = g.ui_t * 2.2 + i * 1.05
                px, py = int(width / 2 + math.cos(a) * (width / 2 - 5)), int(height / 2 + math.sin(a * 1.3) * (height / 2 - 4))
                panel.fill(color, (px, py, 3, 3))
        panel.set_alpha(int(255 * fade))
        y = int(lerp(60, 94, clamp(k, 0.0, 1.3)))
        surface.blit(panel, ((g.disp.width - width) // 2, y))

    def draw_chip(self, surface, y):
        """A small tag top-left while an event runs: its name, what it does and how long is left. Returns its height."""
        ev = self.event
        if ev is None or ev.state == 'warn':
            return 0
        f = self.mode.game.font
        rar = SURGE_RARITY[ev.rarity]
        label = self.label()
        text = ev.cfg['name'] if label is None else label
        width = min(168, max(120, f.render(text, 1).get_width() + 18))
        rect = pygame.Rect(10, y, width, 26)
        pygame.draw.rect(surface, (26, 18, 46), rect, border_radius=8)
        pygame.draw.rect(surface, rar['color'], rect, 2, border_radius=8)
        shown = f.render(text, 1, WHITE)
        if shown.get_width() > width - 14:
            shown = shown.subsurface((0, 0, width - 14, shown.get_height()))
        surface.blit(shown, (rect.x + 7, rect.y + 5))
        if ev.state == 'active':
            share = 1.0 - clamp((ev.age - ev.warn) / max(1.0, ev.duration), 0, 1)
            if ev.sequence:
                share = 1.0 - clamp(len([p for p in ev.seq_pairs if p.scored]) / float(SURGE['sequences'][ev.sequence]), 0, 1)
        else:
            share = 0.0
        track = pygame.Rect(rect.x + 7, rect.y + 17, width - 14, 4)
        pygame.draw.rect(surface, (70, 58, 100), track)
        surface.fill(rar['color'], (track.x, track.y, int(track.w * share), track.h))
        return 30


def clean_powerup_data(raw):
    """Power-Up mode's own save section, repaired field by field (a bad field only resets itself)."""
    out = {'best': 0, 'games': 0, 'pipes': 0, 'collected': 0, 'longest': 0.0, 'saved': 0,
           'used': {k: 0 for k in POWERUP_KINDS}, 'events': {}, 'stats': {}}
    if not isinstance(raw, dict):
        return out
    for key in ('best', 'games', 'pipes', 'collected', 'saved'):
        value = raw.get(key)
        if isinstance(value, int) and not isinstance(value, bool) and value >= 0:
            out[key] = value
    value = raw.get('longest')
    if isinstance(value, (int, float)) and not isinstance(value, bool) and 0 <= value < 1e9:
        out['longest'] = float(value)
    used = raw.get('used')
    if isinstance(used, dict):
        for kind in POWERUP_KINDS:
            value = used.get(kind)
            if isinstance(value, int) and not isinstance(value, bool) and value >= 0:
                out['used'][kind] = value
    events = raw.get('events')
    if isinstance(events, dict):                       # event id -> how often it has been met
        for eid, value in events.items():
            if eid in SURGE_EVENTS and isinstance(value, int) and not isinstance(value, bool) and value >= 0:
                out['events'][eid] = value
    if isinstance(raw.get('stats'), dict):
        out['stats'] = raw['stats']
    return out


class GameMode:
    id, name, badge, tagline = 'mode', 'MODE', '', ''
    lines = ()
    difficulty, difficulty_label = 2, 'MEDIUM'
    accent = (255, 255, 255)
    fill = (40, 32, 60)                            # card colour on the mode screen
    ghost_allowed = False                          # the Ghost Replay belongs to Classic
    profile_extras = ()                            # extra Player Profile stats: 'powerups', 'shields', 'events'

    def __init__(self, game):
        self.game = game

    # lifecycle ---------------------------------------------------------------
    def enter(self):
        pass

    def leave(self):
        pass

    def reset_round(self):
        pass

    def round_ready(self):
        """The new round is set up and waiting on the start screen (called after the Game's own reset)."""
        pass

    def begin_run(self):
        pass

    def on_death(self):
        pass

    # simulation hooks ------------------------------------------------------------
    def time_scale(self):
        return 1.0

    def score_modifier(self):
        return 1

    def gravity_scale(self):
        return 1.0

    def pair_plan(self, previous):
        """None = the Game builds the next pipe pair the classic way. A mode may return
        {'spacing': px or None, 'gap': px, 'top': px}."""
        return None

    def on_weather_event(self, kind, weather_id):
        pass

    def update(self, dt):
        pass

    def on_scroll(self, dx):
        pass

    def on_pair(self, previous, new):
        pass

    def on_pass(self, pair):
        pass

    def absorb_hit(self, hit):
        return False

    def shift(self, dh):
        pass

    def bird_visible(self):
        return True

    # input -----------------------------------------------------------------------
    def on_key(self, key):
        return False

    def on_click(self, pos):
        return False

    # drawing -----------------------------------------------------------------------
    def draw_world_back(self, surface):
        pass

    def draw_back(self, surface):
        pass

    def draw_front(self, surface):
        pass

    def draw_screen(self, surface):
        pass

    def draw_hud(self, surface):
        pass

    def draw_icon(self, surface, rect, t, hover):
        pass

    # scoring and statistics (Classic: the original behaviour) ---------------------------
    def run_score(self):
        return self.game.score

    def best(self):
        return 0

    def store_best(self, score):
        pass

    def count_pipe(self):
        pass

    def stats_dict(self):
        return {}

    def stats_rows(self):
        return []


class ClassicMode(GameMode):
    id, name, badge = 'classic', 'CLASSIC', 'ORIGINAL'
    tagline = 'THE ORIGINAL HAPPY BIRD'
    lines = ('FLAP THROUGH THE PIPES.', 'NO TRICKS. JUST YOU.')
    difficulty, difficulty_label = 3, 'HARD'
    accent = (255, 190, 64)
    fill = (66, 48, 40)
    ghost_allowed = True

    def best(self):
        return self.game.save['best']

    def store_best(self, score):
        self.game.save.set(best=score)

    def count_pipe(self):
        self.game.save.data['pipes_total'] += 1          # written to disk when the run ends

    def stats_dict(self):
        return self.game.save.data['stats']

    def stats_rows(self):
        g, s = self.game, self.game.save.data['stats']
        return [('BEST', str(g.save['best'])), ('RUNS', str(s.get('last_runs', 0))),
                ('PIPES', str(g.save['pipes_total'])), ('BEST COMBO', str(s.get('best_combo', 0))),
                ('BEST POINTS', str(s.get('best_points', 0))),
                ('PLAY TIME', fmt_duration(s.get('play_seconds', 0.0))),
                ('ACHIEVEMENTS', '%d' % g.achievements.count)]

    def draw_icon(self, surface, rect, t, hover):
        g = self.game
        pipe, edge = (118, 196, 66), DARK
        for top, h in ((rect.y + 2, 20), (rect.bottom - 22, 20)):
            pygame.draw.rect(surface, edge, (rect.x + 9, top, 20, h))
            pygame.draw.rect(surface, pipe, (rect.x + 11, top, 16, h - 2))
            cap = top + h - 6 if top == rect.y + 2 else top
            pygame.draw.rect(surface, edge, (rect.x + 6, cap, 26, 7))
            pygame.draw.rect(surface, pipe, (rect.x + 8, cap + 1, 22, 5))
        frames = g.assets.skins[g.skin_index].frames
        bird = frames[int(t * 8) % len(frames)]
        surface.blit(bird, bird.get_rect(center=(rect.centerx + 12, rect.centery + round(5 * math.sin(t * 4)))))


class PowerUpMode(GameMode):
    """Power-Up mode (v2.2.0 "Surge"): a calm start that builds into a wild run.
      - power-ups work the moment they are touched (bigger pick-up area, no inventory, no keys)
      - shields are the only defence: up to three, they never expire, one is spent per hit
      - pipes vary in spacing, gap size and height - always passable (PipeDirector)
      - systems switch on one after another (ProgressionManager) and random events join in (RandomEventManager)
    The mode talks to the Game only through the GameMode hooks."""
    id, name, badge = 'powerup', 'POWER-UP', 'SPECIAL'
    tagline = 'CALM START. WILD SKIES.'
    lines = ('SHIELDS, STORMS AND METEORS.', 'EVERY RUN FEELS DIFFERENT.')
    difficulty, difficulty_label = 3, 'DYNAMIC'
    accent = (178, 128, 255)
    fill = (30, 22, 60)
    TIMED = ('slow', 'magnet', 'multiplier')            # the collectibles that run on a timer
    profile_extras = ('powerups', 'shields', 'events')

    def __init__(self, game):
        super().__init__(game)
        modes = game.save.data['modes']
        modes['powerup'] = clean_powerup_data(modes.get('powerup'))
        self.rng = random.Random()                 # private: never changes the pipes' random numbers
        self.icons, self.halos, self.fields, self.strips = {}, {}, {}, {}
        self.layers = {}
        self.bubble = self.streak = None
        self.prog = ProgressionManager()
        self.shields = ShieldManager()
        self.cue = CueDirector(game.audio)
        self.fx = FxPool(SURGE['fx']['cap'])
        self.director = PipeDirector(game, self.rng)
        self.meteors = MeteorField(self)
        self.events = RandomEventManager(self)
        self.reset_state()

    @property
    def data(self):
        return self.game.save.data['modes']['powerup']

    def reset_state(self):
        self.items = []
        self.timers = {k: 0.0 for k in self.TIMED}          # time left while a collectible is active
        self.pop = {k: 0.0 for k in POWERUP_KINDS}          # activation animation timers
        self.layer_pop = [0.0, 0.0, 0.0]                    # a shield layer appearing
        self.hit_flash = 0.0                                # a shield absorbing a hit
        self.pips_pop = 0.0
        self.slow_k = 0.0                                   # 0..1, how far slow motion has eased in
        self.grace_t = 0.0                                  # invulnerable time after a shield absorbed a hit
        self.points = 0
        self.pu_pairs = 0
        self.since_spawn = 0
        self.used_run, self.collected_run = set(), 0
        self.magnet_collects = self.mult_passes = 0
        self.weather_changes_run = 0
        self.weather_done = False
        self.weather_open = False
        self.notes, self.rings, self.after = [], [], []
        self.after_t = 0.0
        self.star = None
        self.t = 0.0
        self.prog.reset()
        self.shields.reset()
        self.cue.reset()
        self.fx.clear()
        self.meteors.clear()
        self.director.reset()
        self.events.reset()

    # lifecycle ---------------------------------------------------------------------
    def enter(self):
        self.reset_state()

    def leave(self):
        self.reset_state()                                # nothing leaks into the next mode
        wm = self.game.weather
        wm.manager.hold, wm.manager.only, wm.extra = False, None, {}

    def reset_round(self):
        self.reset_state()

    def round_ready(self):
        """A fresh round is waiting on the start screen: the calm start. Sunny sky, daytime, weather frozen."""
        g = self.game
        g.weather.force('sunny')
        g.night_start = g.night_target = False
        g.night_mix = 0.0
        self.weather_control()

    def begin_run(self):
        self.data['games'] += 1
        self.prog.reset()
        self.weather_open = False

    # weather: frozen on Sunny until the weather phase opens -------------------------------------
    def weather_control(self):
        g = self.game
        sys_ = g.weather
        wm = sys_.manager
        if g.state == 'ready':
            wm.hold, wm.only = True, None
            return
        on = self.prog.weather_on
        wm.hold = (not on) or self.events.busy()           # events and the calm start both pause the weather timer
        if on and not self.weather_open:
            self.weather_open = True
            wm.t, wm.dur = 0.0, self.rng.uniform(*SURGE['weather']['first_change'])
        if self.weather_changes_run == 0:
            wm.only = SURGE['weather']['first_rarities']
        else:
            wm.only = self.prog.weather_rarities() or SURGE['weather']['first_rarities']

    def on_weather_event(self, kind, wid):
        g = self.game
        if g.state != 'play' or not self.weather_open:
            return
        if kind == 'begin':
            self.weather_changes_run += 1
            self.cue.play('pu_weather', 1)
        elif kind == 'active' and self.weather_changes_run >= 1 and not self.weather_done:
            self.weather_done = True                        # the first weather transition has been survived
            g.emit('pu_weather_done', weather=wid)

    # scoring and statistics ---------------------------------------------------------
    def run_score(self):
        return self.points

    def best(self):
        return self.data['best']

    def store_best(self, score):
        self.data['best'] = score
        self.game.save.set()

    def stats_dict(self):
        return self.data['stats']

    def stats_rows(self):
        d, s = self.data, self.data['stats']
        rows = [('BEST', str(d['best'])), ('GAMES', str(d['games'])), ('PIPES', str(d['pipes'])),
                ('COLLECTED', str(d['collected'])), ('LONGEST', fmt_duration(d['longest'])),
                ('BEST COMBO', str(s.get('best_combo', 0)))]
        rows += [(POWERUP['kinds'][k]['name'], str(d['used'][k])) for k in POWERUP_KINDS]
        rows += [('HITS SHIELDED', str(d['saved'])), ('EVENTS SEEN', '%d/%d' % (len(d['events']), len(SURGE_EVENTS)))]
        return rows

    def score_modifier(self):
        return POWERUP['kinds']['multiplier']['factor'] if self.timers['multiplier'] > 0 else 1

    def on_pass(self, pair):
        g = self.game
        factor = self.score_modifier()
        self.points += factor
        self.data['pipes'] += 1
        if factor > 1:
            self.mult_passes += 1
            cx, cy = g.bird.center
            for _ in range(5):
                g.particles.add(cx + self.rng.uniform(-10, 10), cy, self.rng.uniform(-40, 40),
                                self.rng.uniform(-170, -80), 0.55, (255, 226, 110), 5, gravity=200)
        g.emit('pu_score', score=self.points, kinds=len(self.used_run), mult_passes=self.mult_passes,
               pipes=g.score, lost=self.shields.spent_run, gained=self.shields.gained_run)

    def on_death(self):
        self.data['longest'] = max(self.data['longest'], self.game.run_secs)
        self.items = []
        self.timers = {k: 0.0 for k in self.TIMED}
        self.slow_k = 0.0
        self.events.abort()
        self.meteors.clear()
        self.fx.clear()
        self.star = None
        self.game.weather.extra = {}

    # simulation -------------------------------------------------------------------------
    def time_scale(self):
        k = self.slow_k * self.slow_k * (3 - 2 * self.slow_k)               # smoothstep
        return 1.0 - (1.0 - POWERUP['kinds']['slow']['scale']) * k

    def gravity_scale(self):
        return self.events.gravity() if self.game.state == 'play' else 1.0

    def active_count(self):
        return sum(1 for v in self.timers.values() if v > 0)

    def bird_visible(self):
        return self.grace_t <= 0 or int(self.t * 12) % 2 == 0

    def update(self, dt):
        g = self.game
        self.t += dt
        self.cue.update(dt)
        for table in (self.pop,):
            for key in list(table):
                table[key] -= dt
                if table[key] <= 0:
                    del table[key]
        self.layer_pop = [max(0.0, v - dt) for v in self.layer_pop]
        self.hit_flash = max(0.0, self.hit_flash - dt)
        self.pips_pop = max(0.0, self.pips_pop - dt)
        if self.notes:
            for note in self.notes:
                note[2] += dt
            self.notes = [n for n in self.notes if n[2] < n[3]]
        if self.rings:
            for ring in self.rings:
                ring['age'] += dt
            self.rings = [r for r in self.rings if r['age'] < r['life']]
        self.events.banner_t += dt
        self.weather_control()
        if g.state != 'play':
            return
        sdt = dt * self.time_scale()                         # time as the bird experiences it (slow motion)
        self.prog.update(dt, g.score)
        self.announce_progress()
        cfg = POWERUP['kinds']
        for kind in self.TIMED:
            if self.timers[kind] > 0:
                self.timers[kind] -= dt
                if self.timers[kind] <= 0:
                    self.expire(kind)
        target = 1.0 if self.timers['slow'] > 0 else 0.0
        step = dt / cfg['slow']['ease']
        self.slow_k += clamp(target - self.slow_k, -step, step)
        self.grace_t = max(0.0, self.grace_t - dt)
        self.update_items(dt)
        self.update_star(sdt)
        if self.prog.events_on:
            self.events.update(dt, sdt)
        self.meteors.update(sdt)
        if g.state != 'play':                                # a meteor ended the run
            return
        self.apply_environment(dt, sdt)
        scene = g.weather
        settings = scene.settings
        limit = int(SURGE['fx']['cap'] * settings.scale * clamp(scene.scene.quality, SURGE['fx']['min_quality'], 1.0))
        self.fx.limit = min(self.fx.cap, limit) if settings.particles else min(self.fx.cap, 24)
        self.fx.update(sdt, g.disp.width, g.disp.height, g.disp.ground_y)
        if self.slow_k > 0.15:                               # afterimages while time is slowed
            self.after_t -= dt
            if self.after_t <= 0:
                self.after_t = 0.06
                x, y = g.bird.center
                self.after.insert(0, (x, y, g.bird.angle, g.bird.frame))
                del self.after[4:]
        elif self.after:
            self.after = []

    def apply_environment(self, dt, sdt):
        """What the running event does to the bird: a bounded sideways push, small vertical air pockets, a tremor."""
        g, bird, ev = self.game, self.game.bird, self.events
        home = g.bird_x()
        push = ev.bird_dx()
        bird.x = clamp(home + push, 8, g.disp.width - bird.skin.width - 8)
        ay = ev.bird_ay()
        if ay:
            bird.vy += ay * sdt
        shake = ev.shake()
        if shake > 0:
            g.shake = max(g.shake, shake)
        g.weather.extra = ev.ambience()

    def announce_progress(self):
        prog = self.prog
        while prog.fresh:
            kind, name = prog.fresh.pop(0)
            if kind == 'phase':
                text = {'weather': 'THE SKY AWAKENS', 'powerups': 'POWER-UPS ONLINE',
                        'events': 'STORMS ARE COMING'}[name]
                self.note(text, (255, 236, 160))
                self.cue.play('pu_phase', 1)

    def expire(self, kind):
        cfg = POWERUP['kinds'][kind]
        self.timers[kind] = 0.0
        x, y = self.game.bird.center
        self.add_ring(x, y, cfg['color'], 14, 40, 0.4)
        self.cue.play('pu_end', 1)
        self.note('%s OFF' % cfg['name'], cfg['color'])

    # pick-ups ---------------------------------------------------------------------------
    def reach(self, kind):
        """Effective pick-up radius: always bigger than the drawn icon (see SURGE['hitbox'])."""
        hb = SURGE['hitbox']
        mult = min(hb['max'], hb.get(kind, hb['default']))
        bird = self.game.bird
        return hb['sprite_radius'] * mult + min(bird.skin.width, bird.skin.height) / 2.0 * 0.8

    def blocked(self, ax, ay, bx, by):
        """True if a pipe stands between two points: nothing can be picked up (or pulled) through an obstacle."""
        g = self.game
        pipe_w = g.assets.pipe_w
        left, right = min(ax, bx), max(ax, bx)
        for pair in g.pipes:
            if pair.x > right:
                break
            if pair.x + pipe_w < left:
                continue
            top, bottom = pair.gap_top, pair.gap_top + pair.gap
            for i in range(9):
                k = i / 8.0
                px, py = ax + (bx - ax) * k, ay + (by - ay) * k
                if pair.x <= px <= pair.x + pipe_w and (py < top or py > bottom):
                    return True
        return False

    def update_items(self, dt):
        if not self.items:
            return
        g = self.game
        bx, by = g.bird.center
        magnet = POWERUP['kinds']['magnet']
        keep = []
        for item in self.items:
            if item['taken']:
                continue
            item['age'] += dt
            dx, dy = bx - item['x'], by - item['y']
            dist = math.hypot(dx, dy)
            if self.timers['magnet'] > 0 and 0 < dist < magnet['radius'] and not self.blocked(item['x'], item['y'], bx, by):
                speed = magnet['pull'] * (0.35 + 0.65 * (1.0 - dist / magnet['radius'])) * dt
                move = min(speed, dist)
                item['x'] += dx / dist * move
                item['y'] += dy / dist * move
                dist = math.hypot(bx - item['x'], by - item['y'])
            if dist <= self.reach(item['kind']) and not self.blocked(item['x'], item['y'], bx, by):
                self.collect(item)
            elif item['x'] > -40:
                keep.append(item)
        self.items = keep

    def on_scroll(self, dx):
        for item in self.items:
            item['x'] -= dx
        if self.star is not None:
            self.star['x'] -= dx * 0.5                        # far away: moves at half the speed of the pipes

    def shift(self, dh):
        for item in self.items:
            item['y'] += dh
        for ring in self.rings:
            ring['y'] += dh
        self.after = [(x, y + dh, a, f) for x, y, a, f in self.after]
        if self.star is not None:
            self.star['y'] += dh
        for m in self.meteors.pool:
            if m.alive:
                m.y += dh
                del m.trail[:]
        self.director.plan = None                             # planned heights belonged to the old window size

    # spawning --------------------------------------------------------------------------
    def pair_plan(self, previous):
        return self.director.plan_after(previous)

    def on_pair(self, previous, new):
        """A new pipe pair appeared: maybe place a collectible half-way between the last two gaps."""
        g, cfg = self.game, POWERUP['spawn']
        self.director.pair_built(new)
        self.events.seq_pair(new)
        self.maybe_star()
        if not self.prog.powerups_on or previous is None:        # Power-ups never spawn in the calm opening
            return
        self.pu_pairs += 1
        if self.pu_pairs < cfg['after_pairs']:
            return
        self.since_spawn += 1
        if len(self.items) >= cfg['max_on_screen'] or self.since_spawn < cfg['min_pairs_between']:
            return
        if self.since_spawn < cfg['pity_pairs'] and self.rng.random() > cfg['chance']:
            return
        kinds = POWERUP['kinds']
        weights = {k: kinds[k]['weight'] for k in POWERUP_KINDS}
        weights['shield'] *= SURGE['shield']['stack_weight'][self.shields.count]
        pick = self.rng.uniform(0, sum(weights.values()))
        kind = POWERUP_KINDS[-1]
        for k in POWERUP_KINDS:
            pick -= weights[k]
            if pick <= 0:
                kind = k
                break
        pipe_w = g.assets.pipe_w
        mid_x = (previous.x + new.x) / 2 + pipe_w / 2
        mid_y = (previous.base_top + previous.gap / 2 + new.base_top + new.gap / 2) / 2
        y = clamp(mid_y + self.rng.uniform(-cfg['jitter'], cfg['jitter']), 60, g.disp.ground_y - 70)
        self.items.append({'kind': kind, 'x': mid_x, 'y': y, 'age': self.rng.uniform(0, 6.0), 'taken': False})
        self.since_spawn = 0

    def collect(self, item):
        """Touching a power-up uses it at once. `taken` makes sure one item can only ever be used one time."""
        if item['taken']:
            return
        item['taken'] = True
        g, kind = self.game, item['kind']
        cfg = POWERUP['kinds'][kind]
        data = self.data
        data['collected'] += 1
        self.collected_run += 1
        if self.timers['magnet'] > 0:
            self.magnet_collects += 1
        x, y = item['x'], item['y']
        self.cue.play('pu_collect', 1)
        self.add_ring(x, y, cfg['color'], 8, 34, 0.35)
        for i in range(10):
            ang = i * math.tau / 10 + self.rng.uniform(-0.2, 0.2)
            speed = self.rng.uniform(80, 190)
            g.particles.add(x, y, math.cos(ang) * speed, math.sin(ang) * speed, 0.5,
                            self.rng.choice((cfg['color'], WHITE)), 5, drag=3.0)
        self.activate(kind)
        g.emit('pu_collect', total=data['collected'], run=self.collected_run, magnet_run=self.magnet_collects)

    def activate(self, kind):
        """The effect of a collected power-up, applied immediately. Taking a timed one that is still running
        simply refills its time; a shield adds a layer (up to the maximum)."""
        g = self.game
        cfg = POWERUP['kinds'][kind]
        self.data['used'][kind] += 1
        self.used_run.add(kind)
        x, y = g.bird.center
        if kind == 'shield':
            self.gain_shield(x, y)
        else:
            self.timers[kind] = cfg['duration']
            self.pop[kind] = 0.4
            self.add_ring(x, y, cfg['color'], 10, 60, 0.5)
            self.cue.later(0.07, {'slow': 'pu_slow', 'magnet': 'pu_magnet', 'multiplier': 'pu_mult'}[kind], 2)
            self.note({'slow': 'SLOW MOTION', 'magnet': 'MAGNET ON',
                       'multiplier': 'X%d SCORE' % cfg.get('factor', 2)}[kind], cfg['color'])
            for _ in range(8):
                ang = self.rng.uniform(0, math.tau)
                g.particles.add(x, y, math.cos(ang) * 120, math.sin(ang) * 120, 0.45, cfg['color'], 5, drag=3.0)
        g.emit('pu_use', kind=kind, distinct_run=len(self.used_run))

    def gain_shield(self, x, y):
        g, sh = self.game, SURGE['shield']
        color = sh['colors'][min(self.shields.count, len(sh['colors']) - 1)]
        if self.shields.add():
            n = self.shields.count
            self.layer_pop[n - 1] = 0.4
            self.pips_pop = 0.4
            self.add_ring(x, y, sh['colors'][n - 1], 14, 70, 0.5)
            self.cue.later(0.07, ('pu_shield', 'pu_shield2', 'pu_shield3')[min(n, 3) - 1], 2)
            self.note('SHIELD %d/%d' % (n, self.shields.max), sh['colors'][n - 1])
            g.emit('pu_shields', count=n, max=self.shields.max, overflow=False)
        else:                                                # the stack is full: it never goes above the maximum
            self.points += sh['full_bonus']
            self.pips_pop = 0.4
            self.add_ring(x, y, color, 14, 56, 0.4)
            self.cue.later(0.07, 'pu_shield_full', 2)
            self.note('SHIELDS FULL +%d' % sh['full_bonus'], color)
            g.emit('pu_shields', count=self.shields.count, max=self.shields.max, overflow=True)

    # taking a hit ------------------------------------------------------------------------
    def absorb_hit(self, hit):
        """Called when the bird touches something. True = survived (the Game does not kill the bird).
        One hit costs exactly one shield; the brief grace period stops the same collision from costing two."""
        if self.grace_t > 0:
            self.keep_alive(hit)
            return True
        if self.shields.count > 0:
            self.break_shield(hit)
            return True
        return False

    def hazard_hit(self, kind):
        """Something other than a pipe or the ground (a meteor) touched the bird."""
        if not self.absorb_hit(kind):
            self.game.kill(kind)

    def keep_alive(self, hit):
        if hit == 'ground':                                 # a hop instead of falling through the floor
            bird = self.game.bird
            bird.y = self.game.disp.ground_y - bird.opaque_bottom - 1
            bird.vy = -FLAP_SPEED

    def break_shield(self, hit):
        g, sh = self.game, SURGE['shield']
        layer = self.shields.count - 1
        color = sh['colors'][min(layer, len(sh['colors']) - 1)]
        self.shields.spend()
        self.data['saved'] += 1
        self.grace_t = sh['grace']
        self.hit_flash = 0.35
        self.pips_pop = 0.4
        x, y = g.bird.center
        self.add_ring(x, y, color, 20, 86, 0.5)
        for i in range(16):
            ang = i * math.tau / 16
            g.particles.add(x + math.cos(ang) * 24, y + math.sin(ang) * 24, math.cos(ang) * 210,
                            math.sin(ang) * 210, 0.5, self.rng.choice((color, WHITE)), 6, drag=2.5)
        self.cue.play('pu_break', 4)
        g.shake = max(g.shake, 0.35)
        self.note('SHIELD LOST' if self.shields.count else 'LAST SHIELD GONE', color)
        self.keep_alive(hit)
        g.emit('pu_block', count_run=self.shields.spent_run, left=self.shields.count)

    def impact(self, x, y, radius, ground):
        """A meteor ends: sparks and a ring. Ground impacts are quieter and never shake the screen."""
        g = self.game
        self.add_ring(x, y, (255, 170, 80), 6, 30 + radius * 2, 0.4)
        for _ in range(8 if ground else 12):
            ang = self.rng.uniform(-math.pi, 0) if ground else self.rng.uniform(0, math.tau)
            speed = self.rng.uniform(70, 220)
            self.fx.add('spark', x, y, math.cos(ang) * speed, math.sin(ang) * speed, self.rng.uniform(0.3, 0.6), 4,
                        self.rng.choice(((255, 214, 120), (255, 150, 70), (255, 240, 200))))
        if not ground:
            g.shake = max(g.shake, 0.25)
        self.cue.play('pu_impact', 2)

    # the hidden star (Easter egg) --------------------------------------------------------------
    def maybe_star(self):
        g = self.game
        if (self.star is None and self.prog.phase >= 1 and g.night_mix > 0.5
                and self.rng.random() < SURGE['ach']['star_chance']):
            self.star = {'x': g.disp.width + 24.0, 'y': self.rng.uniform(70, max(100, g.disp.ground_y - 120)),
                         'age': 0.0}

    def update_star(self, sdt):
        star = self.star
        if star is None:
            return
        star['age'] += sdt
        if star['x'] < -20:
            self.star = None
            return
        bx, by = self.game.bird.center
        if math.hypot(star['x'] - bx, star['y'] - by) <= 22 + self.game.bird.skin.height / 2.0:
            self.found_star()

    def found_star(self):
        g = self.game
        x, y = self.star['x'], self.star['y']
        self.star = None
        stats = self.data['stats']
        stats['stars'] = stats.get('stars', 0) + 1
        self.add_ring(x, y, (255, 226, 130), 6, 60, 0.7)
        for i in range(14):
            ang = i * math.tau / 14
            g.particles.add(x, y, math.cos(ang) * 130, math.sin(ang) * 130, 0.7,
                            self.rng.choice(((255, 226, 130), WHITE)), 5, drag=2.2)
        self.cue.play('pu_discover', 3)
        self.note('A WISH COMES TRUE', (255, 226, 130))
        g.emit('pu_easter', total=stats['stars'])

    def note(self, text, color):
        if not text:
            return
        image = self.game.font.render(text, 2, color, outline=DARK).copy()
        self.notes.append([image, 0.0, 0.0, 1.5])
        del self.notes[:-2]

    def add_ring(self, x, y, color, r0, r1, life):
        if len(self.rings) < 10:
            self.rings.append({'x': x, 'y': y, 'color': color, 'r0': r0, 'r1': r1, 'age': 0.0, 'life': life})

    # input (nothing to press: every power-up works on pick-up) --------------------------------------
    def on_key(self, key):
        return False

    def on_click(self, pos):
        return False                                         # every tap flaps

    # cached art ------------------------------------------------------------------------------
    def icon(self, kind, size=36):
        key = (kind, size)
        image = self.icons.get(key)
        if image is None:
            base = self.icons.get((kind, 36))
            if base is None:
                base = self.icons[(kind, 36)] = self.build_icon(kind)
            image = base if size == 36 else pygame.transform.scale(base, (size, size))
            self.icons[key] = image
        return image

    def build_icon(self, kind):
        color = POWERUP['kinds'][kind]['color']
        s = pygame.Surface((36, 36), pygame.SRCALPHA)
        pygame.draw.circle(s, DARK, (18, 18), 18)
        pygame.draw.circle(s, tuple(int(c * 0.45) for c in color), (18, 18), 16)
        pygame.draw.circle(s, color, (18, 18), 16, 2)
        pygame.draw.circle(s, tuple(min(255, c + 70) for c in color), (12, 11), 3)
        if kind == 'shield':
            pygame.draw.polygon(s, WHITE, [(18, 7), (27, 10), (26, 20), (18, 29), (10, 20), (9, 10)])
            pygame.draw.polygon(s, color, [(18, 11), (23, 13), (22, 20), (18, 25), (14, 20), (13, 13)])
        elif kind == 'slow':
            pygame.draw.circle(s, WHITE, (18, 18), 9, 2)
            pygame.draw.line(s, WHITE, (18, 18), (18, 12), 2)
            pygame.draw.line(s, WHITE, (18, 18), (22, 21), 2)
        elif kind == 'magnet':
            steps = [i * math.pi / 10 for i in range(11)]
            outer = [(18 + 10 * math.cos(a), 18 + 10 * math.sin(a)) for a in steps]
            inner = [(18 + 5 * math.cos(a), 18 + 5 * math.sin(a)) for a in steps]
            pygame.draw.polygon(s, WHITE, outer + inner[::-1])
            pygame.draw.rect(s, WHITE, (8, 9, 5, 9))
            pygame.draw.rect(s, WHITE, (23, 9, 5, 9))
            pygame.draw.rect(s, color, (8, 9, 5, 4))
            pygame.draw.rect(s, color, (23, 9, 5, 4))
        else:
            label = self.game.font.render('X2', 2, WHITE, outline=DARK)
            s.blit(label, label.get_rect(center=(18, 19)))
        return s

    def halo(self, kind):
        image = self.halos.get(kind)
        if image is None:
            color = POWERUP['kinds'][kind]['color']
            image = pygame.Surface((60, 60), pygame.SRCALPHA)
            for radius, alpha in ((28, 22), (23, 30), (18, 40)):
                pygame.draw.circle(image, color + (alpha,), (30, 30), radius)
            self.halos[kind] = image
        return image

    def layer_sprite(self, index):
        """One shield layer: a soft disc with a ring and a highlight. Each layer has its own colour and size."""
        image = self.layers.get(index)
        if image is None:
            color = SURGE['shield']['colors'][index]
            radius = 21 + 7 * index
            size = radius * 2 + 8
            image = pygame.Surface((size, size), pygame.SRCALPHA)
            c = size // 2
            pygame.draw.circle(image, color + (34,), (c, c), radius)
            pygame.draw.circle(image, color + (210,), (c, c), radius, 2)
            pygame.draw.arc(image, (255, 255, 255, 220), pygame.Rect(c - radius + 3, c - radius + 3, radius * 2 - 6, radius * 2 - 6),
                            2.3, 3.3, 3)
            self.layers[index] = image
        return image

    def edge_strips(self, color, depth=26, alpha=70):
        d = self.game.disp
        key = (color, d.width, d.height)
        strips = self.strips.get(key)
        if strips is None:
            self.strips = {k: v for k, v in self.strips.items() if k[1:] == key[1:]}
            top = pygame.Surface((d.width, depth), pygame.SRCALPHA)
            left = pygame.Surface((depth, d.height), pygame.SRCALPHA)
            for i in range(depth):
                a = int(alpha * (1 - i / depth) ** 2)
                pygame.draw.line(top, color + (a,), (0, i), (d.width, i))
                pygame.draw.line(left, color + (a,), (i, 0), (i, d.height))
            strips = (top, pygame.transform.flip(top, False, True), left, pygame.transform.flip(left, True, False))
            self.strips[key] = strips
        return strips

    def blit_edges(self, surface, color, alpha):
        top, bottom, left, right = self.edge_strips(color)
        d = self.game.disp
        for image, pos in ((top, (0, 0)), (bottom, (0, d.height - bottom.get_height())),
                           (left, (0, 0)), (right, (d.width - right.get_width(), 0))):
            image.set_alpha(int(clamp(alpha, 0, 255)))
            surface.blit(image, pos)

    # drawing ------------------------------------------------------------------------------------
    def playing(self):
        return self.game.state in ('play', 'dying')

    def draw_world_back(self, surface):
        """Behind the pipes: sky effects (darkness, lightning, cosmic sky) and the hidden star."""
        if not self.playing():
            return
        self.events.draw_sky(surface)
        star = self.star
        if star is not None:
            twinkle = 0.5 + 0.5 * math.sin(star['age'] * 7.0)
            x, y = int(star['x']), int(star['y'])
            c = (255, int(210 + 45 * twinkle), int(110 + 90 * twinkle))
            surface.fill(c, (x - 1, y - 5, 3, 11))
            surface.fill(c, (x - 5, y - 1, 11, 3))
            surface.fill(WHITE, (x - 1, y - 1, 3, 3))

    def draw_back(self, surface):
        g = self.game
        if not self.playing():
            return
        self.events.draw_mid(surface)                         # fog, wind and rain: over the pipes, under the bird
        for item in self.items:
            self.draw_item(surface, item)
        if SURGE['hitbox']['debug']:
            for item in self.items:
                pygame.draw.circle(surface, (255, 0, 0), (int(item['x']), int(item['y'])), int(self.reach(item['kind'])), 1)
        if self.timers['magnet'] > 0:
            self.draw_magnet(surface)
        if self.after:
            rgb = POWERUP['kinds']['slow']['color']
            for i, (x, y, angle, frame) in enumerate(self.after):
                image = g.ghost.renderer.image(g.bird.skin, frame, angle, rgb, (110, 78, 50, 28)[i] * self.slow_k, False)
                if image is not None:
                    surface.blit(image, image.get_rect(center=(round(x), round(y))))

    def draw_item(self, surface, item):
        kind, age = item['kind'], item['age']
        x, y = item['x'], item['y'] + 4 * math.sin(age * 3.0)
        halo = self.halo(kind)
        surface.blit(halo, halo.get_rect(center=(round(x), round(y))))
        icon = self.icon(kind)
        squash = 0.55 + 0.45 * abs(math.cos(age * 2.2))                       # a slow coin-like turn
        width = max(6, int(36 * squash))
        surface.blit(pygame.transform.scale(icon, (width, 36)), (round(x - width / 2), round(y - 18)))
        color = POWERUP['kinds'][kind]['color']
        for i in range(3):
            ang = age * 3.2 + i * math.tau / 3
            surface.fill(WHITE if i == 0 else color, (round(x + 24 * math.cos(ang)) - 1, round(y + 24 * math.sin(ang)) - 1, 3, 3))

    def draw_magnet(self, surface):
        g, cfg = self.game, POWERUP['kinds']['magnet']
        bx, by = g.bird.center
        radius = cfg['radius']
        field = self.fields.get(radius)
        if field is None:
            field = pygame.Surface((radius * 2 + 6, radius * 2 + 6), pygame.SRCALPHA)
            pygame.draw.circle(field, cfg['color'] + (18,), (radius + 3, radius + 3), radius)
            pygame.draw.circle(field, cfg['color'] + (90,), (radius + 3, radius + 3), radius, 2)
            self.fields[radius] = field
        surface.blit(field, field.get_rect(center=(round(bx), round(by))))
        for i in range(2):                                                    # ripples pulled inwards
            k = ((self.t * 0.9) + i * 0.5) % 1.0
            r = int(radius * (1.0 - k) + 12)
            pygame.draw.circle(surface, cfg['color'], (round(bx), round(by)), r, 1)
        for i in range(6):
            ang = self.t * 1.6 + i * math.tau / 6
            surface.fill(WHITE, (round(bx + radius * math.cos(ang)) - 1, round(by + radius * math.sin(ang)) - 1, 3, 3))

    def draw_front(self, surface):
        g = self.game
        if not self.playing():
            return
        bx, by = g.bird.center
        for ring in self.rings:
            k = ease_out_cubic(ring['age'] / ring['life'])
            r = int(ring['r0'] + (ring['r1'] - ring['r0']) * k)
            pygame.draw.circle(surface, ring['color'], (round(ring['x']), round(ring['y'])), r,
                               max(1, int(3 * (1 - k)) + 1))
        self.draw_shields(surface, bx, by)
        self.meteors.draw_warnings(surface)
        self.meteors.draw(surface)
        self.events.draw_front(surface)

    def draw_shields(self, surface, bx, by):
        """One protective layer per shield: 1 = one glowing bubble, 2 = two nested ones, 3 = three distinct colours."""
        n = self.shields.count
        wobble = 1.0 + (0.12 * math.sin(self.hit_flash * 40) if self.hit_flash > 0 else 0.0)
        for i in range(n):
            image = self.layer_sprite(i)
            pop = self.layer_pop[i]
            scale = wobble
            if pop > 0:
                scale *= 0.3 + 0.7 * ease_out_back(clamp(1 - pop / 0.4, 0, 1))
            if scale != 1.0:
                size = max(8, int(image.get_width() * scale))
                image = pygame.transform.scale(image, (size, size))
            surface.blit(image, image.get_rect(center=(round(bx), round(by))))
            ang = self.t * (1.8 + 0.5 * i) + i * 2.1                           # a spark circling each layer
            r = 21 + 7 * i
            surface.fill(WHITE, (round(bx + r * math.cos(ang)) - 1, round(by + r * math.sin(ang)) - 1, 3, 3))
        if self.hit_flash > 0:
            k = self.hit_flash / 0.35
            pygame.draw.circle(surface, WHITE, (round(bx), round(by)), int(40 - 14 * k), max(1, int(3 * k)))

    def draw_screen(self, surface):
        g = self.game
        if g.view not in ('game', 'modes'):
            return
        self.blit_edges(surface, (138, 82, 255), 100 + 28 * math.sin(g.ui_t * 1.6))     # the mode's neon rim
        if g.state not in ('play', 'dying'):
            return
        if self.timers['multiplier'] > 0:
            self.blit_edges(surface, POWERUP['kinds']['multiplier']['color'], 70 + 25 * math.sin(self.t * 5))
        if self.slow_k > 0.02:
            surface.blit(g.overlay('pu_slow', (96, 70, 190), 44 * self.slow_k), (0, 0))
            if self.streak is None:
                self.streak = pygame.Surface((90, 2), pygame.SRCALPHA)
                for i in range(90):
                    self.streak.fill((220, 210, 255, int(150 * (i / 90))), (i, 0, 1, 2))
            self.streak.set_alpha(int(190 * self.slow_k))
            d = g.disp
            for i in range(8):
                x = d.width - ((self.t * (330 + i * 55) + i * 97) % (d.width + 90))
                surface.blit(self.streak, (round(x), (i * 61 + 23) % max(1, d.ground_y - 10)))
        if self.hit_flash > 0:                                                  # a shield took the blow
            surface.blit(g.overlay('pu_hit', (150, 220, 255), 70 * self.hit_flash / 0.35), (0, 0))
        self.events.draw_screen(surface)

    def draw_hud(self, surface):
        g, f = self.game, self.game.font
        y = 44
        y += self.events.draw_chip(surface, y)
        for kind in self.TIMED:                                                # active effects
            left = self.timers[kind]
            if left <= 0:
                continue
            cfg = POWERUP['kinds'][kind]
            rect = pygame.Rect(10, y, 128, 26)
            pygame.draw.rect(surface, (26, 18, 46), rect, border_radius=8)
            pygame.draw.rect(surface, cfg['color'], rect, 2, border_radius=8)
            surface.blit(self.icon(kind, 22), (rect.x + 3, rect.y + 2))
            label = f.render(cfg['name'], 1, WHITE)
            surface.blit(label, (rect.x + 30, rect.y + 5))
            track = pygame.Rect(rect.x + 30, rect.y + 16, 90, 5)
            pygame.draw.rect(surface, (70, 58, 100), track)
            surface.fill(cfg['color'], (track.x, track.y, int(track.w * clamp(left / cfg['duration'], 0, 1)), track.h))
            y += 30
        if self.notes:                                                          # short messages
            base = 50 + g.assets.numbers[0].get_height() + 14 + 56
            for i, (image, age, _, life) in enumerate(self.notes):
                fade = clamp(min(age / 0.15, (life - age) / 0.4), 0, 1)
                image.set_alpha(int(240 * fade))
                surface.blit(image, image.get_rect(center=(g.disp.width // 2, round(base - 6 * ease_out_cubic(age / life) + i * 20))))
        self.events.draw_banner(surface)
        self.draw_bar(surface)

    def draw_bar(self, surface):
        """The shield counter on the ground: one pip per shield slot, lit while the shield is held."""
        if not (self.prog.powerups_on or self.shields.count):
            return
        g, f = self.game, self.game.font
        n, cap = self.shields.count, self.shields.max
        cx, y = g.disp.width // 2, g.disp.ground_y + 14
        width = cap * 36 + 22
        rect = pygame.Rect(cx - width // 2, y, width, 40)
        pygame.draw.rect(surface, (22, 14, 40), rect, border_radius=9)
        pygame.draw.rect(surface, (88, 78, 110) if not n else SURGE['shield']['colors'][min(n, cap) - 1], rect, 2, border_radius=9)
        for i in range(cap):
            lit = i < n
            pop = self.pips_pop > 0 and i == max(0, n - 1)
            size = 28 + (6 if pop else 0)
            icon = self.icon('shield', size)
            if not lit:
                icon = icon.copy()
                icon.set_alpha(70)
            surface.blit(icon, icon.get_rect(center=(rect.x + 18 + 36 * i + 12, rect.centery)))
        tag = f.render('SHIELDS', 1, (200, 190, 230), outline=DARK)
        surface.blit(tag, tag.get_rect(midtop=(cx, rect.bottom + 4)))

    def draw_icon(self, surface, rect, t, hover):
        cx, cy = rect.center
        core = self.icon('shield', 40)
        surface.blit(self.halo('shield'), self.halo('shield').get_rect(center=(cx, cy)))
        surface.blit(core, core.get_rect(center=(cx, cy + round(2 * math.sin(t * 3)))))
        for i, kind in enumerate(('slow', 'magnet', 'multiplier')):
            ang = t * (1.0 + 0.6 * hover) + i * math.tau / 3
            small = self.icon(kind, 18)
            surface.blit(small, small.get_rect(center=(round(cx + 29 * math.cos(ang)), round(cy + 27 * math.sin(ang)))))


class ModeManager:
    """All modes, in display order, and the one that is selected (remembered in the save file)."""

    def __init__(self, game):
        self.game = game
        self.modes = {}
        for cls in (ClassicMode, PowerUpMode):              # a future mode = one more class here
            mode = cls(game)
            self.modes[mode.id] = mode

    def ordered(self):
        return list(self.modes.values())

    def selected(self):
        return self.modes.get(self.game.save.data['modes'].get('selected')) or self.modes[MODE_DEFAULT]


def mix_color(a, b, k):
    return tuple(int(a[i] + (b[i] - a[i]) * k) for i in range(3))


class AudioSettings:
    """Master and Power-Up sound volumes (percent), stored under 'audio' in the save file."""
    DEFAULTS = {'master': 100, 'powerup': 100, 'weather': 100}

    def __init__(self, save, audio):
        self.save, self.audio = save, audio
        self.values = dict(self.DEFAULTS)
        raw = save['audio']
        for key in self.DEFAULTS:
            value = raw.get(key) if isinstance(raw, dict) else None
            if isinstance(value, int) and not isinstance(value, bool) and value in AUDIO_STEPS:
                self.values[key] = value
        save.data['audio'] = self.values
        self.apply()

    def apply(self):
        self.audio.master = self.values['master'] / 100.0
        self.audio.group_volume['powerup'] = self.values['powerup'] / 100.0
        self.audio.group_volume['weather'] = self.values['weather'] / 100.0

    def set(self, key, value):
        if key in self.DEFAULTS and value in AUDIO_STEPS:
            self.values[key] = value
            self.apply()
            self.save.set()


class ModeScreen:
    """The Game Mode selection screen: one card per registered mode (view 'modes')."""
    OPEN_TIME = 0.35

    def __init__(self, game):
        self.game = game
        self.focus = 0
        self.anim = 0.0
        self.closing = False
        self.hover = {}
        self.sparks = []
        self.rng = random.Random(11)                 # private: cosmetic randomness only
        self.glows, self.shine = {}, None
        self.last_mouse = None

    # opening / closing ------------------------------------------------------------------
    def open(self):
        g = self.game
        modes = g.modes.ordered()
        self.focus = [m.id for m in modes].index(g.mode.id)
        self.anim, self.closing = 0.0, False
        self.hover = {m.id: 0.0 for m in modes}
        self.sparks = []
        self.last_mouse = pygame.mouse.get_pos()
        g.restart_streak = g.quick_streak = 0
        g.view = 'modes'
        g.audio.play('swoosh')

    def close(self):
        if not self.closing:
            self.closing = True
            self.game.audio.play('swoosh')

    def choose(self, index):
        g = self.game
        g.set_mode(g.modes.ordered()[index].id)       # remembered in the save file
        g.audio.play('point')
        self.close()

    # input -------------------------------------------------------------------------------
    def layout(self):
        g, d = self.game, self.game.disp
        n = len(g.modes.ordered())
        width = min(d.width - 40, 440)
        x, top, panel_h = (d.width - width) // 2, 80, 100
        h = int(clamp((d.ground_y - 30 - top - panel_h - 14) / n - 12, 78, 118))
        cards = [pygame.Rect(x, top + i * (h + 12), width, h) for i in range(n)]
        return cards, pygame.Rect(x, top + n * (h + 12) + 2, width, panel_h)

    def on_key(self, key):
        if self.closing:
            return
        n = len(self.game.modes.ordered())
        if key in (K_ESCAPE, K_BACKSPACE, K_g):
            self.close()
        elif key in (K_UP, K_LEFT, K_w):
            self.focus = (self.focus - 1) % n
            self.game.audio.play('swoosh')
        elif key in (K_DOWN, K_RIGHT):
            self.focus = (self.focus + 1) % n
            self.game.audio.play('swoosh')
        elif key in (K_RETURN, K_KP_ENTER, K_SPACE):
            self.choose(self.focus)

    def on_click(self, pos):
        if self.closing:
            return
        if self.game.icon_rects()[0].collidepoint(pos):
            self.close()
            return
        for i, rect in enumerate(self.layout()[0]):
            if rect.collidepoint(pos):
                self.focus = i
                self.choose(i)
                return

    # per frame ------------------------------------------------------------------------------
    def update(self, dt):
        g = self.game
        if g.view != 'modes':
            return
        step = dt / self.OPEN_TIME
        self.anim = clamp(self.anim + (-step if self.closing else step), 0.0, 1.0)
        if self.closing and self.anim <= 0.0:
            g.view, self.closing = 'game', False
            return
        mouse = pygame.mouse.get_pos()
        if mouse != self.last_mouse:                  # hovering a card focuses it
            self.last_mouse = mouse
            for i, rect in enumerate(self.layout()[0]):
                if rect.collidepoint(mouse):
                    self.focus = i
        modes = g.modes.ordered()
        for i, mode in enumerate(modes):
            h = self.hover.get(mode.id, 0.0)
            self.hover[mode.id] = h + clamp((1.0 if i == self.focus else 0.0) - h, -dt * 6, dt * 6)
        rects = self.layout()[0]
        if len(self.sparks) < 36 and self.rng.random() < dt * 14:     # soft sparks rising from the focused card
            r = rects[self.focus]
            accent = modes[self.focus].accent
            self.sparks.append([self.rng.uniform(r.x + 8, r.right - 8), self.rng.uniform(r.centery, r.bottom - 6),
                                self.rng.uniform(-12, 12), self.rng.uniform(-60, -25), 0.0,
                                self.rng.uniform(0.8, 1.5), self.rng.choice((accent, WHITE)),
                                self.rng.choice((2, 3, 3, 4))])
        if self.sparks:
            for s in self.sparks:
                s[0] += s[2] * dt
                s[1] += s[3] * dt
                s[4] += dt
            self.sparks = [s for s in self.sparks if s[4] < s[5]]

    # drawing --------------------------------------------------------------------------------
    def glow(self, accent):
        image = self.glows.get(accent)
        if image is None:
            image = pygame.Surface((470, 170), pygame.SRCALPHA)
            for i in range(14):
                k = i / 13.0
                pygame.draw.ellipse(image, accent + (int(5 + 11 * k),),
                                    (int(k * 70), int(k * 28), 470 - int(k * 140), 170 - int(k * 56)))
            self.glows[accent] = image
        return image

    def draw(self, surface):
        g = self.game
        f, d = g.font, g.disp
        appear = ease_out_cubic(self.anim)
        surface.blit(g.overlay('dim', (0, 0, 0), 205 * appear), (0, 0))
        title = g.fit_text('GAME MODES', d.width - 96, 4, gradient=((255, 226, 92), (244, 128, 36)),
                           outline=DARK, shadow=(60, 40, 52))
        surface.blit(title, title.get_rect(center=(d.width // 2, round(40 - (1 - appear) * 30))))
        modes = g.modes.ordered()
        cards, panel = self.layout()
        for i, (mode, rect) in enumerate(zip(modes, cards)):
            self.draw_card(surface, rect, mode, i, self.anim)
        for x, y, _, _, age, life, color, size in self.sparks:       # drifting light
            k = 1.0 - age / life
            s = max(1, int(size * k))
            surface.fill(color, (round(x), round(y), s, s))
        self.draw_stats(surface, panel, modes[self.focus], appear)
        hint = f.render('ARROWS SELECT   ENTER PLAY   ESC BACK', 1, (255, 236, 160), outline=DARK)
        hint.set_alpha(int(255 * appear))
        surface.blit(hint, hint.get_rect(center=(d.width // 2, d.ground_y - 14)))

    def draw_card(self, surface, rect, mode, index, anim):
        g = self.game
        f, t = g.font, g.ui_t
        h = self.hover.get(mode.id, 0.0)
        selected = mode.id == g.mode.id
        slide = round((1 - ease_out_cubic(clamp(anim * 1.5 - index * 0.3, 0, 1))) * 80)
        r = rect.move(0, slide - round(4 * h)).inflate(round(6 * h), round(6 * h))
        if r.y > g.disp.height:
            return
        accent = mode.accent
        if h > 0.02:                                                   # light behind the focused card
            glow = self.glow(accent)
            glow.set_alpha(int(190 * h))
            surface.blit(glow, glow.get_rect(center=r.center))
        edge = mix_color(DARK, accent, 0.35 + 0.65 * h)
        pygame.draw.rect(surface, edge, r.inflate(4, 4), border_radius=13)
        pygame.draw.rect(surface, mix_color(mode.fill, accent, 0.08 + 0.1 * h), r, border_radius=11)
        # icon window
        box = pygame.Rect(r.x + 10, r.y + 10, 84, r.h - 20)
        pygame.draw.rect(surface, mix_color(mode.fill, (0, 0, 0), 0.45), box, border_radius=9)
        pygame.draw.rect(surface, mix_color(DARK, accent, 0.5), box, 2, border_radius=9)
        surface.set_clip(box.inflate(-4, -4))
        mode.draw_icon(surface, box, t, h)
        surface.set_clip(None)
        # texts
        x0, right = box.right + 14, r.right - 12
        name = g.fit_text(mode.name, right - x0 - 84, 3, fill=WHITE, outline=DARK)
        surface.blit(name, (x0, r.y + 10))
        badge = f.render(mode.badge, 1, DARK)
        chip = badge.get_rect(topright=(right, r.y + 12)).inflate(10, 6)
        pulse = 0.5 + 0.5 * math.sin(t * 3) if mode.id != 'classic' else 0.0
        pygame.draw.rect(surface, mix_color(accent, WHITE, 0.15 + 0.35 * pulse), chip, border_radius=6)
        surface.blit(badge, badge.get_rect(center=chip.center))
        surface.blit(f.render(mode.tagline, 1, accent), (x0, r.y + 40))
        for i, line in enumerate(mode.lines):
            surface.blit(f.render(line, 1, (222, 216, 236)), (x0, r.y + 54 + i * 12))
        base = r.bottom - 22
        surface.blit(f.render('DIFFICULTY', 1, (170, 160, 190)), (x0, base + 1))
        for i in range(3):
            c = (x0 + 70 + i * 12, base + 5)
            pygame.draw.circle(surface, accent if i < mode.difficulty else (74, 64, 94), c, 4)
        surface.blit(f.render(mode.difficulty_label, 1, WHITE), (x0 + 110, base + 1))
        best = f.render('BEST %d' % mode.best(), 2, WHITE, outline=DARK)
        surface.blit(best, best.get_rect(bottomright=(right, r.bottom - 8)))
        if selected:
            tag = f.render('SELECTED', 1, (150, 255, 180), outline=DARK)
            surface.blit(tag, tag.get_rect(topright=(right, r.y + 30)))
        if h > 0.05:                                                   # a sheen sweeping across
            if self.shine is None:
                self.shine = pygame.Surface((36, 160), pygame.SRCALPHA)
                for i in range(36):
                    self.shine.fill((255, 255, 255, int(46 * math.sin(math.pi * i / 36))), (i, 0, 1, 160))
            surface.set_clip(r)
            self.shine.set_alpha(int(255 * h))
            surface.blit(self.shine, (r.x + int(((t * 0.55) % 1.7 - 0.2) * r.w), r.y - 10))
            surface.set_clip(None)

    def draw_stats(self, surface, panel, mode, appear):
        f = self.game.font
        r = panel.move(0, round((1 - appear) * 60))
        pygame.draw.rect(surface, mix_color(DARK, mode.accent, 0.4), r.inflate(4, 4), border_radius=11)
        pygame.draw.rect(surface, (22, 16, 38), r, border_radius=9)
        surface.blit(f.render('%s STATS' % mode.name, 1, mode.accent), (r.x + 12, r.y + 8))
        rows = mode.stats_rows()
        per_col = (len(rows) + 1) // 2
        col_w = (r.w - 24) // 2
        for i, (label, value) in enumerate(rows):
            col, row = divmod(i, per_col)
            x, y = r.x + 12 + col * col_w, r.y + 24 + row * 12
            surface.blit(f.render(label, 1, (160, 150, 184)), (x, y))
            number = f.render(value, 1, WHITE)
            surface.blit(number, number.get_rect(topright=(x + col_w - 12, y)))


# ---------------------------------------------------------------------------
# Weather (v2.1.0): sprites, particles, the scene renderer, the lifecycle manager, discovery
# tracking, the HUD/notifications and the collection screen.
#
#   WeatherSprites ........ every small pre-rendered sprite (built once)
#   WeatherParticle/Pool .. one shared particle type, recycled from a fixed pool
#   WeatherScene .......... draws a set of weather "levels" (0..1 each) and simulates its particles;
#                           the game owns one, the collection preview owns another (isolated)
#   WeatherManager ........ pure logic: selection, durations, transitions (no pygame)
#   WeatherDiscoveryTracker / WeatherSettings ... save-file backed state
#   WeatherSystem ......... glue between the Game and all of the above
#   WeatherCollection ..... the WEATHER COLLECTION screen
# ---------------------------------------------------------------------------
def _smooth(x):
    x = clamp(x, 0.0, 1.0)
    return x * x * (3 - 2 * x)


def _clean_int(value, low=0, high=10 ** 9):
    return int(clamp(value, low, high)) if isinstance(value, int) and not isinstance(value, bool) else low


def _gradient_color(stops, k):
    for (a, ca), (b, cb) in zip(stops, stops[1:]):
        if k <= b:
            return lerp_color(ca, cb, clamp((k - a) / max(1e-6, b - a), 0, 1))
    return stops[-1][1]


class WeatherSprites:
    """Small sprites for every particle kind. Built once; nothing here is created per frame."""

    def __init__(self):
        self._cache = {}
        self.rain = [self._streak(n, t, 0.21, (178, 208, 242, 215)) for n, t in ((9, 1), (14, 1), (20, 2))]
        self.storm = [self._streak(n, t, 0.36, (200, 216, 248, 235)) for n, t in ((12, 1), (18, 2), (26, 2))]
        self.snow = [self._flake(s) for s in (2, 3, 4, 5)]
        self.wind = [self._wind(n) for n in (34, 56, 84)]
        self.wisp = [self._wisp(n) for n in (70, 110, 160)]
        self.splash = self.dot((196, 222, 250), 2)
        self.petals = []
        for shape in range(3):
            for color in ((255, 184, 210), (240, 148, 186)):
                for size in (7, 10):
                    self.petals.append(self._petal(shape, color, size))
        self.leaves = [self._leaf(c) for c in ((126, 176, 92), (196, 164, 92), (150, 190, 110))]
        self.sun = self._disc(22, ((255, 200, 80), (255, 226, 120), (255, 246, 190)))
        self.sun_low = self._disc(30, ((255, 120, 60), (255, 170, 80), (255, 214, 130)))
        self.moon = self._moon()
        self.galaxy = self._galaxy()
        self.fog = [self._fog(h, seed) for h, seed in ((120, 1), (100, 2), (84, 3))]
        self.aurora_slices = {}

    # -- builders --------------------------------------------------------------------
    def dot(self, color, size):
        key = ('dot', color, size)
        if key not in self._cache:
            s = pygame.Surface((size, size), pygame.SRCALPHA)
            s.fill(color)
            self._cache[key] = s
        return self._cache[key]

    def plus(self, color, size):
        key = ('plus', color, size)
        if key not in self._cache:
            s = pygame.Surface((size, size), pygame.SRCALPHA)
            m = size // 2
            s.fill(color, (m, 0, 1, size))
            s.fill(color, (0, m, size, 1))
            s.fill(lerp_color(color, WHITE, 0.6), (m, m, 1, 1))
            self._cache[key] = s
        return self._cache[key]

    def glow(self, color, radius):
        key = ('glow', color, radius)
        if key not in self._cache:
            s = pygame.Surface((radius * 2, radius * 2), pygame.SRCALPHA)
            for i in range(radius, 0, -1):
                k = 1 - i / radius
                pygame.draw.circle(s, (*color, int(150 * k * k + 4 * k)), (radius, radius), i)
            self._cache[key] = s
        return self._cache[key]

    @staticmethod
    def _streak(length, thick, slant, rgba):
        dx = int(length * slant)
        s = pygame.Surface((dx + thick + 2, length + 2), pygame.SRCALPHA)
        pygame.draw.line(s, rgba, (dx + 1, 1), (1, length), thick)
        return s

    @staticmethod
    def _flake(size):
        s = pygame.Surface((size, size), pygame.SRCALPHA)
        s.fill((250, 252, 255, 235))
        if size >= 4:
            s.fill((0, 0, 0, 0), (0, 0, 1, 1))
            s.fill((0, 0, 0, 0), (size - 1, size - 1, 1, 1))
        return s

    @staticmethod
    def _wind(length):
        s = pygame.Surface((length, 2), pygame.SRCALPHA)
        for x in range(length):
            a = int(210 * math.sin(math.pi * (x + 0.5) / length) ** 1.5)
            s.fill((240, 248, 255, a), (x, 0, 1, 1 if x % 7 else 2))
        return s

    @staticmethod
    def _wisp(width):
        h = max(8, width // 6)
        s = pygame.Surface((width, h), pygame.SRCALPHA)
        for i in range(5, 0, -1):
            k = i / 5
            pygame.draw.ellipse(s, (255, 255, 255, int(70 * (1 - k) + 14)),
                                (int(width * (1 - k) / 2), int(h * (1 - k) / 2), int(width * k) + 1, int(h * k) + 1))
        return s

    @staticmethod
    def _petal(shape, color, size):
        s = pygame.Surface((size, size), pygame.SRCALPHA)
        deep = lerp_color(color, (200, 90, 140), 0.35)
        if shape == 0:
            pygame.draw.ellipse(s, color, (1, size // 3, size - 2, size // 2 + 1))
        elif shape == 1:
            r = max(2, size // 4)
            pygame.draw.circle(s, color, (size // 2 - r // 2, size // 2), r)
            pygame.draw.circle(s, color, (size // 2 + r // 2, size // 2), r)
            s.fill(deep, (size // 2, size // 2 - 1, 1, 2))
        else:
            pygame.draw.polygon(s, color, [(size // 2, 1), (size - 2, size // 2), (size // 2, size - 2), (2, size // 2)])
            s.fill(deep, (size // 2, size - 4, 1, 2))
        return [pygame.transform.rotate(s, a * 30) for a in range(12)]

    @staticmethod
    def _leaf(color):
        s = pygame.Surface((7, 4), pygame.SRCALPHA)
        pygame.draw.ellipse(s, color, (0, 0, 7, 4))
        s.fill(lerp_color(color, DARK, 0.4), (1, 2, 5, 1))
        return [pygame.transform.rotate(s, a * 45) for a in range(8)]

    @staticmethod
    def _disc(r, colors):
        s = pygame.Surface((r * 2 + 2, r * 2 + 2), pygame.SRCALPHA)
        c = (r + 1, r + 1)
        pygame.draw.circle(s, colors[0], c, r)
        pygame.draw.circle(s, colors[1], c, int(r * 0.82))
        pygame.draw.circle(s, colors[2], (c[0] - r // 6, c[1] - r // 6), int(r * 0.55))
        return s

    @staticmethod
    def _moon():
        r = 17
        s = pygame.Surface((r * 2 + 2, r * 2 + 2), pygame.SRCALPHA)
        c = (r + 1, r + 1)
        pygame.draw.circle(s, (206, 214, 236), c, r)
        pygame.draw.circle(s, (240, 244, 255), (c[0] - 2, c[1] - 2), r - 3)
        for dx, dy, rr in ((-5, -4, 3), (5, 3, 4), (-2, 8, 2), (7, -7, 2)):
            pygame.draw.circle(s, (200, 208, 230), (c[0] + dx, c[1] + dy), rr)
        return s

    @staticmethod
    def _galaxy():
        w, h = 150, 74
        s = pygame.Surface((w, h), pygame.SRCALPHA)
        rng = random.Random(11)
        for i in range(520):
            arm = i % 2
            k = rng.random() ** 0.8
            ang = k * 5.2 + arm * math.pi
            rad = k * 66
            x = w / 2 + math.cos(ang) * rad + rng.gauss(0, 2.6)
            y = h / 2 + math.sin(ang) * rad * 0.42 + rng.gauss(0, 1.3)
            if 0 <= x < w and 0 <= y < h:
                col = lerp_color((255, 236, 255), (140, 110, 255) if arm else (110, 200, 255), k)
                s.set_at((int(x), int(y)), (*col, int(255 * (1 - 0.7 * k))))
        for i in range(10, 0, -1):
            pygame.draw.circle(s, (255, 230, 255, int(24 * (1 - i / 10) ** 1.5 * 10)), (w // 2, h // 2), i)
        return s

    @staticmethod
    def _fog(height, seed):
        """A horizontally tileable fog bank."""
        width = 480
        s = pygame.Surface((width, height), pygame.SRCALPHA)
        rng = random.Random(seed)
        for _ in range(9):
            bw, bh = rng.randint(130, 240), rng.randint(height // 2, height - 4)
            bx, by = rng.randint(0, width - 1), rng.randint(0, height - bh)
            blob = pygame.Surface((bw, bh), pygame.SRCALPHA)
            for i in range(6, 0, -1):
                k = i / 6
                pygame.draw.ellipse(blob, (240, 244, 250, int(34 * (1 - k) + 6)),
                                    (int(bw * (1 - k) / 2), int(bh * (1 - k) / 2), int(bw * k) + 1, int(bh * k) + 1))
            for ox in (-width, 0, width):
                s.blit(blob, (bx + ox, by))
        return s

    def aurora_slice(self, color, step, height):
        key = (color, step, height)
        if key not in self.aurora_slices:
            s = pygame.Surface((step + 1, height), pygame.SRCALPHA)
            for y in range(height):
                k = y / height
                a = (k ** 2.3) * (1.0 if k < 0.86 else (1 - k) / 0.14)
                s.fill((*color, int(235 * a)), (0, y, step + 1, 1))
            if len(self.aurora_slices) > 12:
                self.aurora_slices.clear()
            self.aurora_slices[key] = s
        return self.aurora_slices[key]

    def meteor(self, theta_deg, length, thick, bright):
        key = ('meteor', int(theta_deg // 10), length // 10, thick, bright)
        if key not in self._cache:
            s = pygame.Surface((length, thick * 2 + 4), pygame.SRCALPHA)
            cy = s.get_height() // 2
            for x in range(length):
                k = (x / length) ** 1.6
                col = lerp_color((120, 150, 255), (255, 255, 255), k)
                s.fill((*col, int(235 * k)), (x, cy - thick // 2, 1, thick))
            if bright:
                for x in range(length - 2, length):
                    s.fill((255, 255, 255, 255), (x, cy - thick, 1, thick * 2))
                pygame.draw.circle(s, (255, 250, 220, 255), (length - 3, cy), thick + 1)
            else:
                s.fill((255, 255, 255, 255), (length - 2, cy - thick // 2, 2, thick))
            self._cache[key] = pygame.transform.rotate(s, -(key[1] * 10 + 5))
        return self._cache[key]


_P_FIELDS = ('x', 'y', 'vx', 'vy', 'ax', 'ay', 'life', 'max_life', 'alpha', 'size', 'angle', 'spin',
             'frames', 'src', 'kind', 'phase', 'freq', 'sway', 'wk', 'layer', 'floor', 'tw', 'acc', 'fin', 'fout')


class WeatherParticle:
    """The one particle type every weather shares: position, velocity, acceleration, life, opacity,
    size, rotation, colour (through its sprite frames), animation (frames/twinkle) and a trail
    (baked into the meteor sprite, plus sparks shed behind the bright ones)."""
    __slots__ = _P_FIELDS

    def reset(self):
        self.x = self.y = self.vx = self.vy = self.ax = self.ay = 0.0
        self.life = self.max_life = 1.0
        self.alpha, self.size, self.angle, self.spin = 255, 1.0, 0.0, 0.0
        self.frames, self.src, self.kind = None, '', ''
        self.phase, self.freq, self.sway, self.wk = 0.0, 1.0, 0.0, 0.0
        self.layer, self.floor, self.tw, self.acc = 1, 1e9, False, 0.0
        self.fin, self.fout = 0.15, 0.3


class WeatherScene:
    """Simulates and draws weather. It only needs sprites, a settings object (effects / particles /
    scale) and its own size, so the game and the collection preview can each have one."""

    def __init__(self, sprites, cfg, seed=None):
        self.sprites, self.cfg = sprites, cfg
        self.rng = random.Random(seed)
        self.w = self.h = self.ground_y = 0
        self.ground_w = 336
        self.levels = {}
        self.t = 0.0
        self.night_mix = 0.0
        self.quality = 1.0
        self.pool = [WeatherParticle() for _ in range(WEATHER_POOL)]
        for p in self.pool:
            p.reset()
        self.free = list(self.pool)
        self.active, self._born = [], []
        self.count = Counter()
        self.acc = {}
        self.wind = 0.0
        self.clouds, self._cloud_sprites = [], {}
        self.stars = []
        self._grad, self._tint, self._flash_surf, self._neb, self._bow, self._ring = {}, None, None, None, None, None
        self._snow_strip = None
        self.fog_x = [0.0, 0.0, 0.0]
        self.ground_x = 0.0
        self.flash = 0.0
        self.bolt = None
        self.next_strike = self.rng.uniform(*WEATHER_LIGHTNING_GAP)
        self.on_strike = None                  # callback(); only the real game scene sets it
        self.intro = False                     # cosmic arrival animation (real transitions only)

    # -- setup -----------------------------------------------------------------------
    def resize(self, w, h, ground_y, ground_w=336):
        self.w, self.h, self.ground_y, self.ground_w = w, h, ground_y, ground_w
        self._grad.clear()
        self._tint = self._flash_surf = self._neb = self._bow = self._ring = self._snow_strip = None
        rng = random.Random(5)
        sky_h = max(1, ground_y - 110)
        count = int(clamp(w * ground_y / 9500, 6, 36))
        self.clouds = [dict(x=rng.uniform(-80, w), y=rng.uniform(10, max(30, ground_y * 0.55)),
                            layer=i % 3, variant=rng.randrange(5), thr=((i * 7) % count + 0.5) / count)
                       for i in range(count)]
        n = int(clamp(w * sky_h / 6200, 24, 280))
        self.stars = [(rng.uniform(0, w), rng.uniform(0, sky_h), rng.uniform(0, 6.28), rng.randrange(8), rng.random())
                      for _ in range(n)]

    def set_levels(self, levels):
        self.levels = {k: v for k, v in levels.items() if v > 0.001}

    def warm(self, seconds=9.0):
        """Pre-simulate so particles already fill the scene (used for instant weather)."""
        for _ in range(int(seconds / 0.1)):
            self.update(0.1)

    # -- particles ---------------------------------------------------------------------
    def _take(self):
        if not self.free:
            return None
        p = self.free.pop()
        p.reset()
        return p

    def _cap(self, wid):
        return int(WEATHER[wid]['cap'] * self.cfg.scale * self.quality)

    def _spawn(self, kind, src):
        p = self._take()
        if p is None:
            return False
        r, S, w, gy = self.rng, self.sprites, self.w, self.ground_y
        p.kind, p.src = kind, src
        p.phase = r.uniform(0, 6.28)
        if kind in ('rain', 'storm_rain'):
            storm = kind == 'storm_rain'
            p.layer = 1 if r.random() < 0.6 else 0
            p.vy = (r.uniform(780, 1050) if storm else r.uniform(620, 860)) * (0.8 if p.layer == 0 else 1.0)
            slant = 0.36 if storm else 0.21
            p.vx = -p.vy * slant
            bank = S.storm if storm else S.rain
            p.frames = [bank[r.randrange(0, 2) if p.layer == 0 else r.randrange(1, 3)]]
            p.alpha = (140 if p.layer == 0 else 205) * (0.9 if storm else 1.0)
            p.x, p.y = r.uniform(-20, w + gy * slant + 20), r.uniform(-40, -4)
            p.floor = gy - (r.uniform(0, 45) if p.layer == 0 else -2)
            p.wk, p.life, p.fin, p.fout = 0.4, 10.0, 0.05, 0.0
        elif kind == 'snow':
            i = r.randrange(4)
            p.frames = [S.snow[i]]
            p.layer = 1 if i >= 2 else 0
            p.vy = r.uniform(34, 92) * (0.6 + i * 0.15)
            p.sway, p.freq, p.wk = r.uniform(8, 22), r.uniform(0.8, 2.0), 1.0
            p.alpha = 235 if p.layer else 170
            p.x, p.y = r.uniform(-10, w + 10), r.uniform(-12, -3)
            p.floor, p.life, p.fin, p.fout = gy - r.uniform(0, 30), 30.0, 0.2, 0.0
        elif kind == 'petal':
            p.frames = S.petals[r.randrange(len(S.petals))]
            p.layer = 1 if r.random() < 0.7 else 0
            p.vy, p.vx = r.uniform(28, 60), r.uniform(-30, 10)
            p.sway, p.freq, p.wk = r.uniform(18, 40), r.uniform(0.9, 1.8), 1.0
            p.spin = r.uniform(-2.8, 2.8)
            p.alpha = 235 if p.layer else 170
            p.x, p.y = r.uniform(0, w + 60), r.uniform(-14, -4)
            p.floor, p.life, p.fin, p.fout = gy - r.uniform(0, 25), 30.0, 0.2, 0.0
        elif kind == 'wind':
            p.frames = [S.wind[r.randrange(3)]]
            p.layer = 0 if r.random() < 0.7 else 1
            p.vx, p.vy = -r.uniform(520, 900), r.uniform(-14, 14)
            p.x, p.y = w + 90, r.uniform(20, gy - 30)
            p.alpha, p.life = r.uniform(80, 150), (w + 220) / -p.vx
            p.fin, p.fout = 0.1, 0.25
        elif kind == 'leaf':
            p.frames = S.leaves[r.randrange(3)]
            p.layer = 1
            p.vx, p.vy = -r.uniform(180, 320), r.uniform(-30, 30)
            p.ay, p.spin, p.sway, p.freq = 12.0, r.uniform(-9, 9), r.uniform(30, 60), r.uniform(2, 4)
            p.x, p.y, p.alpha = w + 20, r.uniform(40, gy - 70), 230
            p.floor, p.life = gy - 4, (w + 100) / -p.vx
        elif kind == 'mote':
            col = {'sunny': (255, 246, 190), 'sunset': (255, 214, 126), 'foggy': (232, 236, 244)}.get(src, (240, 240, 240))
            p.frames = [S.dot(col, r.choice((2, 2, 3)))]
            p.vx, p.vy = r.uniform(-16, -3), r.uniform(-9, 2)
            p.x, p.y = r.uniform(0, w), r.uniform(20, gy - 60)
            p.life, p.alpha, p.tw, p.freq, p.layer = r.uniform(5, 9), 190, True, r.uniform(1.5, 3.0), r.randrange(2)
            p.fin, p.fout = 0.8, 0.8
        elif kind == 'wisp':
            p.frames = [S.wisp[r.randrange(3)]]
            p.vx = -r.uniform(10, 30)
            p.x, p.y = w + 30, r.uniform(20, gy * 0.6)
            p.layer, p.alpha, p.life, p.fin, p.fout = 0, 90, (w + 200) / -p.vx, 1.5, 1.5
        elif kind == 'glimmer':
            col = {'aurora': (150, 255, 210), 'night': (206, 220, 255)}.get(src, (255, 255, 255))
            p.frames = [S.plus(col, r.choice((3, 3, 5)))]
            p.x, p.y = r.uniform(0, w), r.uniform(8, max(20, gy - 140))
            p.vy, p.life, p.alpha, p.tw, p.freq = -r.uniform(1, 5), r.uniform(3, 6), 220, True, r.uniform(2, 4)
            p.layer, p.fin, p.fout = 0, 0.7, 0.7
        elif kind == 'sparkle':
            col = r.choice(((255, 150, 150), (255, 226, 140), (150, 255, 170), (150, 226, 255), (206, 170, 255), (255, 255, 255)))
            p.frames = [S.plus(col, 5)]
            p.x, p.y = r.uniform(0, w), r.uniform(30, gy - 100)
            p.vy, p.life, p.alpha, p.tw, p.freq = -r.uniform(2, 10), r.uniform(1.6, 3.2), 230, True, r.uniform(3, 6)
            p.layer, p.fin, p.fout = r.randrange(2), 0.5, 0.6
        elif kind == 'cosmic_glow':
            col = r.choice(((176, 110, 255), (90, 220, 255), (255, 110, 220)))
            p.frames = [S.glow(col, r.choice((5, 7, 9)))]
            p.x, p.y = r.uniform(0, w), r.uniform(10, gy - 90)
            p.vx, p.vy = r.uniform(-12, 12), r.uniform(-14, 6)
            p.life, p.alpha, p.tw, p.freq = r.uniform(4, 8), 190, True, r.uniform(1, 2.5)
            p.layer, p.fin, p.fout = r.randrange(2), 1.0, 1.2
        elif kind == 'meteor':
            bright = r.random() < 0.14
            theta = r.choice((r.uniform(125, 150),) * 4 + (r.uniform(30, 55),))
            length = int(r.uniform(150, 200) if bright else r.uniform(48, 110))
            thick = 3 if bright else r.choice((1, 2))
            speed = r.uniform(820, 980) if bright else r.uniform(480, 800)
            ang = math.radians(theta)
            p.frames = [S.meteor(theta, length, thick, bright)]
            p.angle, p.size = ang, length
            p.vx, p.vy = math.cos(ang) * speed, math.sin(ang) * speed
            p.x = r.uniform(w * 0.3, w * 1.15) if p.vx < 0 else r.uniform(-w * 0.1, w * 0.7)
            p.y = r.uniform(-30, gy * 0.35)
            p.layer, p.alpha, p.life = 0, 255 if bright else 215, 2.2
            p.floor, p.fin, p.fout = gy * 0.85, 0.05, 0.3
            p.acc = 1.0 if bright else 0.0
        elif kind == 'splash':
            p.frames = [S.splash]
            p.vx, p.vy, p.ay = r.uniform(-30, 30), -r.uniform(30, 70), 340
            p.life, p.alpha, p.fin, p.fout, p.layer = 0.28, 190, 0.0, 0.1, 1
        elif kind == 'spark':
            p.frames = [S.dot((255, 240, 190), 2)]
            p.vx, p.vy, p.ay = r.uniform(-30, 30), r.uniform(-10, 30), 60
            p.life, p.alpha, p.fin, p.fout, p.layer = 0.45, 230, 0.0, 0.3, 0
        else:
            self.free.append(p)
            return False
        p.max_life = p.life
        self._born.append(p)
        self.count[src] += 1
        return True

    def update(self, dt):
        self.t += dt
        lv = self.levels
        # wind (decorative only)
        wind = sum(WEATHER[w].get('wind', 0.0) * v for w, v in lv.items())
        self.wind += (wind - self.wind) * min(1.0, dt * 2.0)
        for i, sp in enumerate((14, 24, 38)):
            self.fog_x[i] = (self.fog_x[i] + sp * dt * (1 + 2 * abs(self.wind) / 220)) % 480
        self._update_clouds_time(dt)
        self._update_lightning(dt)
        # emitters
        if self.cfg.particles and self.cfg.effects:
            for wid, level in lv.items():
                cap = self._cap(wid)
                for kind, rate in WEATHER[wid]['emit']:
                    key = (wid, kind)
                    self.acc[key] = min(4.0, self.acc.get(key, 0.0) + rate * level * self.cfg.scale * self.quality * dt)
                    while self.acc[key] >= 1.0:
                        self.acc[key] -= 1.0
                        if self.count[wid] < cap:
                            self._spawn(kind, wid)
        # simulate
        alive, gy, w = [], self.ground_y, self.w
        sin, free, sparks = math.sin, self.free, []
        clear = not (self.cfg.particles and self.cfg.effects)
        for p in self.active:
            p.life -= dt
            dead = p.life <= 0 or clear or lv.get(p.src, 0.0) <= 0.0
            if not dead:
                p.vx += p.ax * dt
                p.x += self.wind * p.wk * dt * 0.08          # decorative drift only
                p.vy += p.ay * dt
                p.x += p.vx * dt
                p.y += p.vy * dt
                if p.sway:
                    p.x += p.sway * sin(self.t * p.freq + p.phase) * dt
                p.angle += p.spin * dt
                if p.y > p.floor or p.x < -260 or p.x > w + 260 or p.y < -300:
                    if p.kind == 'rain' and p.layer == 1 and p.y > p.floor and self.rng.random() < 0.3:
                        sparks.append(('splash', p.src, p.x, gy))
                    if p.kind == 'storm_rain' and p.layer == 1 and p.y > p.floor and self.rng.random() < 0.2:
                        sparks.append(('splash', p.src, p.x, gy))
                    dead = True
                elif p.acc:
                    p.acc += dt
                    if p.acc > 1.04:
                        p.acc = 1.0
                        sparks.append(('spark', p.src, p.x, p.y))
            if dead:
                self.count[p.src] -= 1
                free.append(p)
            else:
                alive.append(p)
        self.active = alive
        for kind, src, x, y in sparks:
            if self.count[src] < self._cap(src) + 8 and self._spawn(kind, src):
                self._born[-1].x, self._born[-1].y = x, y
        if self._born:
            self.active.extend(self._born)
            self._born = []

    def scroll(self, dx):
        self.ground_x = (self.ground_x + dx) % self.ground_w
        for c in self.clouds:
            k = (0.05, 0.09, 0.15)[c['layer']]
            c['x'] -= dx * k
            self._wrap(c)

    # -- clouds ----------------------------------------------------------------------
    def _cloud_img(self, palette, variant, layer):
        key = (palette, variant, layer)
        img = self._cloud_sprites.get(key)
        if img is None:
            base = make_cloud(random.Random(variant * 17 + 3), CLOUD_COLORS[palette])
            scale = (1.0, 1.4, 1.9)[layer]
            img = pygame.transform.scale(base, (int(base.get_width() * scale), int(base.get_height() * scale)))
            img.set_alpha(None)
            self._cloud_sprites[key] = img
        return img

    def _wrap(self, c):
        width = 200
        if c['x'] + width < 0:
            c['x'] += self.w + width + self.rng.randint(0, 80)

    def _cloud_mix(self):
        amount, speed, total = Counter(), 0.0, 0.0
        for wid, v in self.levels.items():
            pal, amt, spd = WEATHER[wid]['clouds']
            if amt > 0:
                amount[pal] += amt * v
            speed += spd * v
            total += v
        return amount, (speed / total if total else 1.0)

    def _update_clouds_time(self, dt):
        _, spd = self._cloud_mix()
        for c in self.clouds:
            c['x'] -= (6, 11, 18)[c['layer']] * spd * dt
            self._wrap(c)

    # -- lightning ---------------------------------------------------------------------
    def _update_lightning(self, dt):
        storm = self.levels.get('thunderstorm', 0.0)
        self.flash = max(0.0, self.flash - dt / 0.45)
        if storm > 0.6 and self.cfg.effects:
            self.next_strike -= dt
            if self.next_strike <= 0:
                self.next_strike = self.rng.uniform(*WEATHER_LIGHTNING_GAP)
                self.flash = 1.0
                x = self.rng.uniform(self.w * 0.1, self.w * 0.9)
                y, pts = -4, [(x, -4)]
                while y < self.ground_y * 0.62:
                    y += self.rng.uniform(16, 34)
                    x += self.rng.uniform(-18, 18)
                    pts.append((x, y))
                self.bolt = pts
                if self.on_strike:
                    self.on_strike()
        if self.flash <= 0:
            self.bolt = None

    # -- drawing -----------------------------------------------------------------------
    def _gradient(self, wid):
        key = (wid, self.w, self.ground_y)
        g = self._grad.get(key)
        if g is None:
            d = WEATHER[wid]
            h = max(1, self.ground_y)
            g = pygame.Surface((self.w, h)).convert()
            for y in range(h):
                g.fill(_gradient_color(d['sky'], y / max(1, h - 1)), (0, y, self.w, 1))
            if len(self._grad) > 6:
                self._grad.clear()
            self._grad[key] = g
        return g

    def _fx_levels(self):
        out = Counter()
        for wid, v in self.levels.items():
            for name in WEATHER[wid]['fx']:
                out[name] += v
        return {k: min(1.0, v) for k, v in out.items()}

    def draw_back(self, surface):
        if not self.cfg.effects or self.w == 0:
            return
        day = 1.0 - 0.75 * self.night_mix
        for wid, v in sorted(self.levels.items(), key=lambda kv: kv[1]):
            d = WEATHER[wid]
            a = d['sky_a'] * v * (day if d.get('day_only') else 1.0)
            if a >= 2:
                g = self._gradient(wid)
                g.set_alpha(int(a))
                surface.blit(g, (0, 0))
        fx = self._fx_levels()
        for name in ('stars', 'stars_dense', 'nebula', 'galaxy', 'aurora', 'moon', 'sun', 'sunset_sun', 'rainbow'):
            if fx.get(name, 0.0) > 0.01:
                getattr(self, 'fx_' + name)(surface, fx[name], day)
        self.draw_clouds(surface)
        for name in ('fog', 'lightning'):
            if fx.get(name, 0.0) > 0.01:
                getattr(self, 'fx_' + name)(surface, fx[name], day)
        if self.intro:
            self.fx_cosmic_intro(surface)
        self.draw_particles(surface, 0)

    def draw_front(self, surface):
        if not self.cfg.effects or self.w == 0:
            return
        self.draw_particles(surface, 1)
        fx = self._fx_levels()
        if fx.get('snowcover', 0.0) > 0.01:
            self.fx_snowcover(surface, fx['snowcover'], 1.0)
        total, rgb = 0.0, [0.0, 0.0, 0.0]
        for wid, v in self.levels.items():
            color, alpha = WEATHER[wid]['tint']
            if WEATHER[wid].get('day_only'):
                alpha *= 1.0 - 0.75 * self.night_mix
            a = alpha * v
            total += a
            for i in range(3):
                rgb[i] += color[i] * a
        if total >= 2:
            if self._tint is None or self._tint.get_size() != (self.w, self.h):
                self._tint = pygame.Surface((self.w, self.h)).convert()
            self._tint.fill(tuple(int(c / total) for c in rgb))
            self._tint.set_alpha(int(min(total, 96)))
            surface.blit(self._tint, (0, 0))

    def draw_particles(self, surface, layer):
        lv, t = self.levels, self.t
        sin = math.sin
        for p in self.active:
            if p.layer != layer:
                continue
            level = lv.get(p.src, 0.0)
            age = p.max_life - p.life
            env = 1.0
            if p.fin and age < p.fin:
                env = age / p.fin
            if p.fout and p.life < p.fout:
                env = min(env, p.life / p.fout)
            a = p.alpha * env * level
            if p.tw:
                a *= 0.55 + 0.45 * sin(t * p.freq + p.phase)
            if a < 4:
                continue
            frames = p.frames
            img = frames[int(p.angle / 0.5236) % 12 if len(frames) == 12 else int(p.angle / 0.7854) % 8 % len(frames)] \
                if len(frames) > 1 else frames[0]
            img.set_alpha(int(a))
            if p.kind == 'meteor':
                half = p.size / 2
                surface.blit(img, (p.x - math.cos(p.angle) * half - img.get_width() / 2,
                                   p.y - math.sin(p.angle) * half - img.get_height() / 2))
            else:
                surface.blit(img, (p.x - img.get_width() / 2, p.y - img.get_height() / 2))

    def draw_clouds(self, surface):
        amount, _ = self._cloud_mix()
        for pal, amt in amount.items():
            amt = min(1.0, amt)
            if amt <= 0.01:
                continue
            for c in self.clouds:
                a = clamp((amt - c['thr']) / 0.15, 0.0, 1.0)
                if a <= 0.02:
                    continue
                img = self._cloud_img(pal, c['variant'], c['layer'])
                img.set_alpha(int(215 * a))
                surface.blit(img, (int(c['x']), int(c['y'])))

    # -- background effects (all take: surface, level, day factor) -----------------------
    def fx_sun(self, surface, lv, day):
        a = lv * day
        if a < 0.03:
            return
        x, y = int(self.w * 0.8), 82
        g = self.sprites.glow((255, 226, 130), 74)
        g.set_alpha(int(255 * a * (0.8 + 0.2 * math.sin(self.t * 1.3))))
        surface.blit(g, g.get_rect(center=(x, y)))
        s = self.sprites.sun
        s.set_alpha(int(255 * a))
        surface.blit(s, s.get_rect(center=(x, y)))

    def fx_sunset_sun(self, surface, lv, day):
        a = lv * day
        if a < 0.03:
            return
        x, y = int(self.w * 0.3), int(self.ground_y - 150 + 4 * math.sin(self.t * 0.4))
        g = self.sprites.glow((255, 150, 80), 120)
        g.set_alpha(int(210 * a))
        surface.blit(g, g.get_rect(center=(x, y)))
        s = self.sprites.sun_low
        s.set_alpha(int(255 * a))
        surface.blit(s, s.get_rect(center=(x, y)))

    def fx_moon(self, surface, lv, day):
        x, y = int(self.w * 0.2), 92
        g = self.sprites.glow((190, 205, 255), 60)
        g.set_alpha(int(200 * lv))
        surface.blit(g, g.get_rect(center=(x, y)))
        m = self.sprites.moon
        m.set_alpha(int(255 * lv))
        surface.blit(m, m.get_rect(center=(x, y)))

    def _stars(self, surface, lv, dense):
        S = self.sprites
        cols = ((255, 255, 255), (190, 210, 255), (255, 240, 200), (255, 190, 240), (170, 240, 255)) if dense \
            else ((255, 255, 255), (190, 210, 255), (255, 240, 200))
        limit = len(self.stars) if dense else max(1, len(self.stars) // 2)
        for x, y, ph, k, big in self.stars[:limit]:
            sprite = S.plus(cols[k % len(cols)], 5) if big > 0.9 else S.dot(cols[k % len(cols)], 2)
            sprite.set_alpha(int(255 * lv * (0.35 + 0.65 * (0.5 + 0.5 * math.sin(self.t * 2.0 + ph)))))
            surface.blit(sprite, (x, y))

    def fx_stars(self, surface, lv, day):
        self._stars(surface, lv, False)

    def fx_stars_dense(self, surface, lv, day):
        self._stars(surface, lv, True)

    def fx_nebula(self, surface, lv, day):
        if self._neb is None:
            q = 4
            w4, h4 = self.w // q + 12, max(1, self.ground_y) // q + 1
            small = pygame.Surface((w4, h4), pygame.SRCALPHA)
            for fx_, fy_, fr, col in ((0.2, 0.25, 0.55, (150, 60, 220)), (0.75, 0.4, 0.5, (40, 190, 230)),
                                      (0.5, 0.75, 0.6, (220, 60, 170)), (0.1, 0.8, 0.4, (90, 70, 230)),
                                      (0.92, 0.1, 0.4, (180, 80, 240))):
                r = int(fr * min(w4, h4 * 1.4)) + 6
                g = self.sprites.glow(col, r)
                small.blit(g, (int(fx_ * w4) - r, int(fy_ * h4) - r))
            self._neb = pygame.transform.smoothscale(small, (w4 * q, h4 * q))
        self._neb.set_alpha(int(150 * lv))
        surface.blit(self._neb, (-24 + int(18 * math.sin(self.t * 0.15)), 0))

    def fx_galaxy(self, surface, lv, day):
        g = self.sprites.galaxy
        g.set_alpha(int(210 * lv * (0.85 + 0.15 * math.sin(self.t * 0.6))))
        surface.blit(g, g.get_rect(center=(int(self.w * 0.76), int(self.ground_y * 0.3))))

    def fx_aurora(self, surface, lv, day):
        step = max(8, self.w // 60)
        bh = max(40, int(self.ground_y * 0.42))
        for i, col in enumerate(((60, 255, 160), (80, 200, 255), (176, 100, 255))):
            sl = self.sprites.aurora_slice(col, step, bh)
            base = self.ground_y * (0.06 + 0.075 * i)
            for j, x in enumerate(range(0, self.w + step, step)):
                y = base + 16 * math.sin(self.t * 0.5 + j * 0.2 + i * 1.7) + 9 * math.sin(self.t * 0.23 + j * 0.07 + i)
                sl.set_alpha(int(255 * lv * (0.5 + 0.5 * math.sin(self.t * 0.7 + j * 0.11 + i * 2.0)) * (0.8 - 0.1 * i)))
                surface.blit(sl, (x, int(y)))

    def fx_rainbow(self, surface, lv, day):
        a = lv * (1.0 - 0.8 * self.night_mix)
        if a < 0.03:
            return
        if self._bow is None:
            r = int(max(self.w * 0.62, self.ground_y * 0.62))
            s = pygame.Surface((self.w, max(1, self.ground_y)), pygame.SRCALPHA)
            c = (self.w // 2, self.ground_y + int(r * 0.12))
            bw = max(5, int(r * 0.045))
            pygame.draw.circle(s, (255, 255, 255, 22), c, r + 8, 8)
            for i, col in enumerate(((255, 80, 80), (255, 150, 60), (255, 220, 70), (90, 220, 110),
                                     (80, 190, 255), (90, 110, 255), (170, 100, 230))):
                pygame.draw.circle(s, (*col, 118), c, r - i * bw, bw + 1)
            self._bow = s
        self._bow.set_alpha(int(255 * a))
        surface.blit(self._bow, (0, 0))

    def fx_fog(self, surface, lv, day):
        for i, (img, alpha, y) in enumerate(zip(self.sprites.fog, (120, 96, 70), (0.34, 0.52, 0.7))):
            img.set_alpha(int(alpha * lv))
            x = -int(self.fog_x[i])
            top = int(self.ground_y * y) - img.get_height() // 2
            while x < self.w:
                surface.blit(img, (x, top))
                x += img.get_width()

    def fx_lightning(self, surface, lv, day):
        if self.flash <= 0.01:
            return
        if self._flash_surf is None:
            self._flash_surf = pygame.Surface((self.w, max(1, self.ground_y))).convert()
            self._flash_surf.fill((196, 210, 255))
        env = min(1.0, self.flash / 0.85) ** 2            # soft: peaks at ~22 % opacity, then eases away
        self._flash_surf.set_alpha(int(56 * env * lv))
        surface.blit(self._flash_surf, (0, 0))
        if self.bolt and self.flash > 0.3:
            pygame.draw.lines(surface, (150, 170, 255), False, self.bolt, 4)
            pygame.draw.lines(surface, (238, 242, 255), False, self.bolt, 2)

    def fx_snowcover(self, surface, lv, day):
        if self._snow_strip is None:
            s = pygame.Surface((self.ground_w, 9), pygame.SRCALPHA)
            rng = random.Random(9)
            x = 0
            while x < self.ground_w:
                wd = rng.randint(10, 28)
                hh = rng.randint(3, 7)
                pygame.draw.ellipse(s, (246, 250, 255, 255), (x, 9 - hh, wd + 4, hh * 2))
                x += wd
            s.fill((0, 0, 0, 0), (0, 8, self.ground_w, 1))
            self._snow_strip = s
        self._snow_strip.set_alpha(int(235 * lv))
        x = -int(self.ground_x)
        while x < self.w:
            surface.blit(self._snow_strip, (x, self.ground_y - 6))
            x += self.ground_w

    def fx_cosmic_intro(self, surface):
        lv = self.levels.get('cosmic', 0.0)
        if not 0.02 < lv < 0.98:
            return
        if self._ring is None:
            self._ring = pygame.Surface((self.w, max(1, self.ground_y)), pygame.SRCALPHA)
        self._ring.fill((0, 0, 0, 0))
        reach = math.hypot(self.w, self.ground_y) * 0.9
        centre = (self.w // 2, int(self.ground_y * 0.45))
        for i, col in enumerate(((176, 120, 255), (96, 224, 255), (255, 120, 220))):
            k = lv * (1.0 - i * 0.14)
            if k > 0.02:
                pygame.draw.circle(self._ring, (*col, int(120 * (1 - lv))), centre, int(reach * k), 3 + i * 2)
        surface.blit(self._ring, (0, 0))

def make_weather_icon(wid):
    """A 24x24 pixel icon for a weather type (procedural, so no image files are needed)."""
    s = pygame.Surface((24, 24), pygame.SRCALPHA)
    draw = pygame.draw

    def cloud(col=(238, 242, 252), dx=0, dy=0):
        draw.circle(s, col, (8 + dx, 14 + dy), 5)
        draw.circle(s, col, (14 + dx, 11 + dy), 6)
        draw.circle(s, col, (18 + dx, 15 + dy), 4)
        draw.rect(s, col, (7 + dx, 14 + dy, 12, 5))

    if wid == 'sunny':
        for i in range(8):
            a = i * math.pi / 4
            draw.line(s, (255, 196, 60), (12 + math.cos(a) * 8, 12 + math.sin(a) * 8), (12 + math.cos(a) * 11, 12 + math.sin(a) * 11), 2)
        draw.circle(s, (255, 214, 70), (12, 12), 6)
        draw.circle(s, (255, 244, 170), (10, 10), 3)
    elif wid == 'cloudy':
        cloud((150, 158, 176), -2, -3)
        cloud((226, 230, 242), 1, 1)
    elif wid == 'rainy':
        cloud((170, 184, 208), 0, -4)
        for x in (8, 13, 18):
            draw.line(s, (92, 156, 240), (x + 1, 15), (x - 1, 21), 2)
    elif wid == 'windy':
        for y, x0, x1 in ((7, 3, 17), (12, 2, 21), (17, 5, 15)):
            draw.line(s, (206, 232, 255), (x0, y), (x1, y), 2)
            draw.arc(s, (206, 232, 255), (x1 - 3, y - 4, 6, 5), -1.6, 2.8, 2)
    elif wid == 'foggy':
        cloud((196, 202, 214), 0, -4)
        for y, x0 in ((16, 3), (19, 6), (22, 2)):
            draw.line(s, (226, 230, 240), (x0, y), (x0 + 16, y), 2)
    elif wid == 'sunset':
        draw.circle(s, (255, 150, 60), (12, 15), 8)
        draw.rect(s, (0, 0, 0, 0), (0, 15, 24, 9))
        for y, col in ((16, (255, 170, 80)), (19, (230, 100, 140)), (22, (140, 80, 190))):
            draw.line(s, col, (2, y), (21, y), 2)
    elif wid == 'night':
        draw.circle(s, (236, 238, 255), (11, 12), 8)
        draw.circle(s, (0, 0, 0, 0), (15, 9), 7)
        for x, y in ((18, 15), (20, 5), (6, 3)):
            s.fill((255, 244, 180), (x, y, 2, 2))
    elif wid == 'snowy':
        for i in range(3):
            a = i * math.pi / 3
            draw.line(s, (214, 238, 255), (12 + math.cos(a) * 10, 12 + math.sin(a) * 10), (12 - math.cos(a) * 10, 12 - math.sin(a) * 10), 2)
        draw.circle(s, WHITE, (12, 12), 3)
    elif wid == 'thunderstorm':
        cloud((98, 106, 130), 0, -5)
        draw.polygon(s, (255, 226, 70), [(13, 12), (8, 19), (12, 19), (10, 24), (17, 16), (13, 16), (15, 12)])
    elif wid == 'rainbow':
        for i, col in enumerate(((255, 80, 80), (255, 190, 60), (90, 220, 110), (90, 150, 255))):
            draw.arc(s, col, (1 + i * 2, 4 + i * 2, 22 - i * 4, 22 - i * 4), 0, math.pi, 2)
        cloud((240, 244, 252), -5, 4)
    elif wid == 'aurora':
        draw.rect(s, (14, 20, 56), (1, 2, 22, 20), border_radius=3)
        for i, col in enumerate(((70, 255, 170), (90, 200, 255), (176, 110, 255))):
            pts = [(2 + x, 8 + i * 4 + 2 * math.sin(x * 0.55 + i)) for x in range(0, 21, 2)]
            draw.lines(s, col, False, pts, 2)
    elif wid == 'meteor_shower':
        for i, dy in enumerate((0, 8)):
            draw.line(s, (150, 176, 255), (3 + i * 5, 3 + dy), (16 + i * 5, 11 + dy), 2)
            draw.circle(s, WHITE, (17 + i * 5, 12 + dy), 2)
        s.fill((255, 244, 180), (4, 17, 2, 2))
    elif wid == 'cherry_blossom':
        for i in range(5):
            a = i * math.tau / 5 - math.pi / 2
            draw.circle(s, (255, 170, 200), (12 + math.cos(a) * 5, 12 + math.sin(a) * 5), 4)
        draw.circle(s, (255, 226, 120), (12, 12), 2)
    else:                                                               # cosmic
        draw.circle(s, (46, 22, 98), (12, 12), 11)
        draw.polygon(s, (255, 150, 235), [(12, 2), (14, 10), (22, 12), (14, 14), (12, 22), (10, 14), (2, 12), (10, 10)])
        s.fill((120, 232, 255), (5, 5, 2, 2))
        s.fill((120, 232, 255), (17, 17, 2, 2))
    return s


class WeatherSettings:
    """Player options, stored under save['weather']['settings']. (The volume lives with the other volumes.)"""
    DEFAULTS = {'effects': True, 'particles': True, 'intensity': 'medium', 'sounds': True, 'frequency': 'normal'}
    CHOICES = {'intensity': tuple(WEATHER_INTENSITY), 'frequency': tuple(WEATHER_FREQUENCY)}

    def __init__(self, save, data):
        self.save = save
        raw = data.get('settings') if isinstance(data.get('settings'), dict) else {}
        self.values = {}
        for key, default in self.DEFAULTS.items():
            value = raw.get(key, default)
            if isinstance(default, bool):
                ok = isinstance(value, bool)
            else:
                ok = value in self.CHOICES[key]
            self.values[key] = value if ok else default
        data['settings'] = self.values

    effects = property(lambda self: self.values['effects'])
    particles = property(lambda self: self.values['particles'])
    sounds = property(lambda self: self.values['sounds'])
    scale = property(lambda self: WEATHER_INTENSITY[self.values['intensity']])
    duration_factor = property(lambda self: WEATHER_FREQUENCY[self.values['frequency']])

    def change(self, key, step=1):
        default = self.DEFAULTS[key]
        if isinstance(default, bool):
            self.values[key] = not self.values[key]
        else:
            choices = self.CHOICES[key]
            self.values[key] = choices[(choices.index(self.values[key]) + step) % len(choices)]
        self.save.set()


class _PreviewConfig:
    effects = particles = True
    scale = 1.0


class WeatherDiscoveryTracker:
    """The permanent collection: which weather has been seen. Sanitises whatever the save file holds."""

    def __init__(self, save):
        self.save = save
        raw = save.data.get('weather')
        raw = raw if isinstance(raw, dict) else {}
        found = []
        for wid in raw.get('discovered', ()) if isinstance(raw.get('discovered'), list) else ():
            if isinstance(wid, str) and wid in WEATHER and wid not in found:
                found.append(wid)
        last = raw.get('last_weather')
        pity = raw.get('pity')
        self.data = {'discovered': found, 'total_discoveries': len(found),
                     'last_weather': last if isinstance(last, str) and last in WEATHER else None,
                     'weather_changes': _clean_int(raw.get('weather_changes')),
                     'pity': float(clamp(pity, 0, 100)) if isinstance(pity, (int, float)) and not isinstance(pity, bool) else 0.0,
                     'settings': raw.get('settings') if isinstance(raw.get('settings'), dict) else {}}
        save.data['weather'] = self.data

    @property
    def count(self):
        return len(self.data['discovered'])

    def has(self, wid):
        return wid in self.data['discovered']

    def by_rarity(self, rarity):
        return sum(1 for w in WEATHER_BY_RARITY[rarity] if self.has(w))

    def discover(self, wid):
        """Record that a weather became active. Returns True the first time only."""
        first = wid not in self.data['discovered']
        if first:
            self.data['discovered'].append(wid)
            self.data['total_discoveries'] = len(self.data['discovered'])
            self.save.set()
        return first

    def record_change(self, wid, pity):
        self.data['last_weather'] = wid
        self.data['weather_changes'] += 1
        self.data['pity'] = pity
        self.save.set()


class WeatherManager:
    """Pure logic: which weather is on, for how long, and how it changes (no drawing, no pygame).
    Weather Selection -> Transition In -> Active -> (Transition Out = the next one's Transition In)."""

    def __init__(self, settings, rng=None, pity=0.0, first=None):
        self.settings = settings
        self.rng = rng or random.Random()
        self.hold = False             # a mode may freeze the change timer (Power-Up mode's calm start)
        self.only = None              # a mode may restrict the categories that can come up next
        self.pity = pity
        self.cur = first if first in WEATHER else self.choose(())
        self.history = [self.cur]
        self.nxt = None
        self.t = 0.0
        self.dur = self.roll_duration(self.cur)
        self.trans_t = self.trans_d = 0.0
        self.events = [('active', self.cur)]

    @property
    def transitioning(self):
        return self.nxt is not None

    @property
    def progress(self):
        return _smooth(self.trans_t / self.trans_d) if self.nxt else 1.0

    @property
    def display_id(self):
        return self.nxt if self.nxt and self.progress >= 0.5 else self.cur

    def probabilities(self, exclude=()):
        """{weather id: probability}: category weight x the weather's share inside its category."""
        raw = self._raw(exclude, self.only)
        if not raw:
            raw = self._raw(exclude, None)
        total = sum(raw.values())
        return {w: v / total for w, v in raw.items()}

    def _raw(self, exclude, only):
        raw = {}
        for rarity, info in WEATHER_RARITY.items():
            if only is not None and rarity not in only:
                continue
            ids = WEATHER_BY_RARITY[rarity]
            total = sum(WEATHER[w]['weight'] for w in ids)
            weight = info['weight']
            if rarity == 'rare':
                weight *= 1.0 + min(WEATHER_PITY_MAX, self.pity * WEATHER_PITY_STEP)
            for w in ids:
                if w not in exclude:
                    raw[w] = weight * WEATHER[w]['weight'] / total
        return raw

    def choose(self, exclude):
        probs = self.probabilities(exclude)
        roll, acc = self.rng.random(), 0.0
        for wid, p in probs.items():
            acc += p
            if roll < acc:
                return wid
        return next(iter(probs))

    def roll_duration(self, wid):
        low, high = WEATHER[wid].get('dur') or WEATHER_RARITY[WEATHER[wid]['rarity']]['dur']
        return self.rng.uniform(low, high) * self.settings.duration_factor

    def begin(self, wid):
        """Start fading to `wid` (also used to force a weather)."""
        self.nxt = wid
        self.trans_t, self.trans_d = 0.0, WEATHER[wid]['fade']
        rarity = WEATHER[wid]['rarity']
        self.pity = 0.0 if rarity == 'rare' else self.pity + 1
        self.history = (self.history + [wid])[-(WEATHER_ANTI_REPEAT + 1):]
        self.events.append(('begin', wid))

    def update(self, dt):
        if self.nxt:
            self.trans_t += dt
            if self.trans_t >= self.trans_d:
                self.cur, self.nxt = self.nxt, None
                self.t, self.dur = 0.0, self.roll_duration(self.cur)
                self.events.append(('active', self.cur))
        elif not self.hold:
            self.t += dt
            if self.t >= self.dur:
                self.begin(self.choose(tuple(self.history[-WEATHER_ANTI_REPEAT:]) + (self.cur,)))
        events, self.events = self.events, []
        return events

    def levels(self):
        if not self.nxt:
            return {self.cur: 1.0}
        k = self.progress
        return {self.cur: 1.0 - k, self.nxt: k}


class WeatherSystem:
    """Everything weather, owned by the Game. The Game calls update / update_ui / scroll / draw_*."""

    def __init__(self, game):
        self.game = game
        self.tracker = WeatherDiscoveryTracker(game.save)
        self.settings = WeatherSettings(game.save, self.tracker.data)
        self.sprites = WeatherSprites()
        self.scene = WeatherScene(self.sprites, self.settings)
        self.scene.on_strike = self._strike
        self.manager = WeatherManager(self.settings, pity=self.tracker.data['pity'])
        self.notes, self.note, self.note_t = [], None, 0.0
        self.thunder = []
        self.extra = {}                    # ambience a mode adds on top of the weather (loop name -> level)
        self.icons = {}
        self.fps_low = self.fps_ok = 0.0
        self._chip_bg = {}
        self._ambience = {}
        d = game.disp
        self.scene.resize(d.width, d.height, d.ground_y, game.assets.ground_w)
        self.scene.set_levels(self.manager.levels())
        self.scene.warm()

    # -- state ---------------------------------------------------------------------------
    @property
    def current(self):
        return self.manager.cur

    @property
    def wants_night(self):
        """Do the night-type weathers want the (existing) night sky? One lighting system, one owner."""
        if not self.settings.effects:
            return False
        return sum(v for w, v in self.manager.levels().items() if WEATHER[w].get('night')) >= 0.5

    def icon(self, wid, size=24):
        key = (wid, size)
        if key not in self.icons:
            base = self.icons.get((wid, 24))
            if base is None:
                base = self.icons[(wid, 24)] = make_weather_icon(wid)
            self.icons[key] = base if size == 24 else pygame.transform.scale(base, (size, size))
        return self.icons[key]

    def resize(self, w, h, ground_y):
        self.scene.resize(w, h, ground_y, self.game.assets.ground_w)

    def scroll(self, dx):
        self.scene.scroll(dx)

    def force(self, wid):
        """Switch to `wid` instantly, without a transition, a note or a statistics entry (a mode's calm start)."""
        m = self.manager
        m.cur, m.nxt = wid, None
        m.t, m.dur = 0.0, m.roll_duration(wid)
        m.trans_t = m.trans_d = 0.0
        m.history = [wid]
        m.events = []
        self.scene.intro = False
        self.scene.set_levels(m.levels())
        self.notes, self.note, self.thunder = [], None, []

    # -- simulation ------------------------------------------------------------------------
    def update(self, dt):
        g = self.game
        for kind, wid in self.manager.update(dt):
            g.mode.on_weather_event(kind, wid)
            if kind == 'begin':
                self.tracker.record_change(wid, self.manager.pity)
                self.scene.intro = wid == 'cosmic'
                if self.tracker.has(wid):
                    self.queue_note('change', wid)
                if WEATHER[wid]['rarity'] in ('rare', 'secret') and self.tracker.has(wid):
                    g.audio.play('wx_change')
            else:                                              # the weather is now genuinely active
                self.scene.intro = False
                first = self.tracker.discover(wid)
                if first:
                    self.queue_note('cosmic' if wid == 'cosmic' else 'discover', wid)
                    g.audio.play(WEATHER_DISCOVER_CUE.get(wid, 'wx_discover'))
                g.emit('weather_discovered', weather=wid, rarity=WEATHER[wid]['rarity'], first=first)
        self.scene.set_levels(self.manager.levels())
        self.scene.night_mix = g.night_mix
        self.scene.update(dt)
        for i in range(len(self.thunder) - 1, -1, -1):
            self.thunder[i] -= dt
            if self.thunder[i] <= 0:
                del self.thunder[i]
                if self.settings.sounds:
                    g.audio.play('wx_thunder')
        self._govern(dt)
        targets = Counter()
        if self.settings.sounds:
            for wid, v in self.manager.levels().items():
                amb = WEATHER[wid].get('ambient')
                if amb:
                    targets[amb[0]] += amb[1] * v
            for name, level in self.extra.items():
                targets[name] += level
        self._ambience = targets

    def _govern(self, dt):
        """If the frame rate stays low, thin out the decorative particles; restore them when it recovers."""
        fps = self.game.clock.get_fps()
        if fps <= 0:
            return
        if fps < WEATHER_LOW_FPS:
            self.fps_low, self.fps_ok = self.fps_low + dt, 0.0
        elif fps > WEATHER_OK_FPS:
            self.fps_ok, self.fps_low = self.fps_ok + dt, 0.0
        if self.fps_low > 2.0 and self.scene.quality > 0.4:
            self.scene.quality, self.fps_low = max(0.4, self.scene.quality - 0.2), 0.0
        elif self.fps_ok > 6.0 and self.scene.quality < 1.0:
            self.scene.quality, self.fps_ok = min(1.0, self.scene.quality + 0.2), 0.0

    def _strike(self):
        self.thunder.append(self.scene.rng.uniform(*WEATHER_THUNDER_DELAY))

    def update_ui(self, dt):
        """Runs even while the game is paused: notification animation and ambience volume/mute."""
        self.game.audio.set_ambience(self._ambience)
        if self.game.view != 'game':                       # banners wait for the main screen (they would cover a menu)
            return
        if self.note is None:
            if self.notes:
                self.note, self.note_t = self.notes.pop(0), 0.0
            return
        self.note_t += dt
        if self.note_t >= self.note_total(self.note[0]):
            self.note = None

    @staticmethod
    def note_times(kind):
        return (0.6, 4.2, 0.8) if kind == 'cosmic' else (WEATHER_NOTE_IN, WEATHER_NOTE_HOLD, WEATHER_NOTE_OUT)

    def note_total(self, kind):
        return sum(self.note_times(kind))

    def queue_note(self, kind, wid):
        self.notes = [n for n in self.notes if n[0] == 'discover' or n[0] == 'cosmic'] if kind == 'change' else self.notes
        if len(self.notes) < 3:
            self.notes.append((kind, wid))

    # -- drawing ---------------------------------------------------------------------------
    def draw_back(self, surface):
        self.scene.draw_back(surface)

    def draw_front(self, surface):
        self.scene.draw_front(surface)

    def chip_rect(self):
        g = self.game
        x = 146 if g.state == 'ready' else 44 if g.state in ('play', 'dying') else 10
        wid = self.manager.display_id
        rarity = WEATHER_RARITY[WEATHER[wid]['rarity']]
        text = '%s - %s' % (WEATHER[wid]['name'], rarity['name'])
        width = g.font.render(text, 1).get_width() + 34
        if x + width > g.disp.width - 46:
            text = WEATHER[wid]['name']
            width = g.font.render(text, 1).get_width() + 34
        return pygame.Rect(x, 13, width, 22), text, rarity['color'], WEATHER[wid]['rarity']

    def draw_hud(self, surface):
        g = self.game
        rect, text, color, rarity = self.chip_rect()
        bg = self._chip_bg.get(rect.size)
        if bg is None:
            bg = pygame.Surface(rect.size, pygame.SRCALPHA)
            pygame.draw.rect(bg, (0, 0, 0, 120), bg.get_rect(), border_radius=7)
            self._chip_bg = {rect.size: bg}
        surface.blit(bg, rect)
        pulse = 0.5 + 0.5 * math.sin(g.ui_t * 3.0)
        edge = lerp_color(DARK, color, 0.35 + 0.65 * pulse) if rarity in ('rare', 'secret') else lerp_color(DARK, color, 0.5)
        pygame.draw.rect(surface, edge, rect, 2, border_radius=7)
        icon = self.icon(self.manager.display_id, 18)
        surface.blit(icon, (rect.x + 5, rect.y + 2 + int(1.2 * math.sin(g.ui_t * 2.6))))
        label = g.font.render(text, 1, WHITE, outline=DARK)
        surface.blit(label, label.get_rect(midleft=(rect.x + 27, rect.centery)))

    def draw_note(self, surface):
        if self.note is None or self.game.view != 'game':
            return
        g, f = self.game, self.game.font
        kind, wid = self.note
        t_in, t_hold, t_out = self.note_times(kind)
        t = self.note_t
        if t < t_in:
            k = ease_out_back(t / t_in)
            fade = t / t_in
        elif t < t_in + t_hold:
            k, fade = 1.0, 1.0
        else:
            k = fade = 1.0 - ease_out_cubic(clamp((t - t_in - t_hold) / t_out, 0, 1))
        d = WEATHER[wid]
        rar = WEATHER_RARITY[d['rarity']]
        width = max(150, min(210, g.disp.width // 2 - 44))
        height = {'change': 40, 'discover': 58, 'cosmic': 66}[kind]
        panel = pygame.Surface((width, height), pygame.SRCALPHA)
        pr = panel.get_rect()
        pulse = 0.5 + 0.5 * math.sin(g.ui_t * 5.0)
        if kind == 'cosmic':
            pygame.draw.rect(panel, (14, 6, 38, 238), pr, border_radius=8)
            for i in range(width - 4):
                panel.fill((*lerp_color((176, 110, 255), (96, 226, 255), 0.5 + 0.5 * math.sin(i * 0.06 + g.ui_t * 3)), 255), (2 + i, 0, 1, 2))
                panel.fill((*lerp_color((255, 110, 220), (176, 110, 255), 0.5 + 0.5 * math.sin(i * 0.06 + g.ui_t * 3)), 255), (2 + i, height - 2, 1, 2))
            pygame.draw.rect(panel, (170, 110, 255), pr, 1, border_radius=8)
            head = f.render('A SECRET SKY OPENS', 1, (206, 186, 255))
            name = f.render('COSMIC', 3, gradient=((255, 160, 235), (110, 230, 255)), outline=(30, 10, 70))
            sub = f.render('RARITY: SECRET', 1, (255, 150, 225))
            panel.blit(head, head.get_rect(midtop=(width // 2, 6)))
            panel.blit(name, name.get_rect(midtop=(width // 2, 19)))
            panel.blit(sub, sub.get_rect(midbottom=(width // 2, height - 5)))
            for i in range(7):                                             # drifting stars around the card
                a = g.ui_t * 1.4 + i * 0.9
                sx, sy = int(width / 2 + math.cos(a) * (width / 2 - 6)), int(height / 2 + math.sin(a * 1.3) * (height / 2 - 4))
                spr = self.sprites.plus(((255, 160, 235), (110, 230, 255), (255, 255, 255))[i % 3], 5)
                panel.blit(spr, (sx - 2, sy - 2))
        else:
            border = lerp_color(DARK, rar['color'], 0.55 + 0.45 * pulse) if d['rarity'] in ('rare', 'secret') else rar['color']
            pygame.draw.rect(panel, (*DARK, 240), pr, border_radius=8)
            pygame.draw.rect(panel, (*lerp_color(DARK, (30, 34, 66), 0.6), 245), pr.inflate(-4, -4), border_radius=7)
            pygame.draw.rect(panel, border, pr, 2, border_radius=8)
            if kind == 'change':
                head = f.render('WEATHER CHANGED', 1, (255, 236, 160))
                name = self.fit_in(f, 'NOW: ' + d['name'], width - 14, 2)
                panel.blit(head, head.get_rect(midtop=(width // 2, 6)))
                panel.blit(name, name.get_rect(midtop=(width // 2, 19)))
            else:
                head = f.render('NEW WEATHER DISCOVERED!', 1, (255, 236, 160))
                name = self.fit_in(f, d['name'], width - 14, 2, gradient=(WHITE, lerp_color(WHITE, rar['color'], 0.7)))
                sub = f.render('RARITY: ' + rar['name'], 1, rar['color'], outline=DARK)
                panel.blit(head, head.get_rect(midtop=(width // 2, 6)))
                panel.blit(name, name.get_rect(midtop=(width // 2, 20)))
                panel.blit(sub, sub.get_rect(midbottom=(width // 2, height - 5)))
                if d['rarity'] == 'rare':
                    for i in range(5):
                        a = g.ui_t * 2.0 + i * 1.26
                        spr = self.sprites.plus((255, 226, 130), 5)
                        panel.blit(spr, (int(width / 2 + math.cos(a) * (width / 2 - 6)) - 2, int(height / 2 + math.sin(a) * (height / 2 - 4)) - 2))
        panel.set_alpha(int(255 * clamp(fade, 0, 1)))
        x = g.disp.width - 10 - width + int((1 - k) * 46)
        surface.blit(panel, (x, 44 if g.toast is None else 70))      # below the achievement banner when it shows

    @staticmethod
    def fit_in(font, text, room, scale, **style):
        while scale > 1 and font.render(text, scale).get_width() > room:
            scale -= 1
        image = font.render(text, scale, **{'fill': WHITE, 'outline': DARK, **style})
        return image if image.get_width() <= room else image.subsurface((0, 0, room, image.get_height()))


class WeatherCollection:
    """The WEATHER COLLECTION screen (view 'weather'): progress, a live preview and the list."""
    ROW_H, HEAD_H, GAP = 52, 28, 6

    def __init__(self, game):
        self.game = game
        self.sel, self.scroll, self.drag = 0, 0.0, None
        self.items, self.content_h = [], 0
        y = 0
        for rarity in WEATHER_RARITY:
            self.items.append(('head', rarity, y, self.HEAD_H))
            y += self.HEAD_H + self.GAP
            for wid in WEATHER_BY_RARITY[rarity]:
                self.items.append(('row', wid, y, self.ROW_H))
                y += self.ROW_H + self.GAP
        self.content_h = y - self.GAP
        self.pscene = WeatherScene(game.weather.sprites, _PreviewConfig(), seed=3)
        self.psurf, self.pshown, self.pnight = None, None, 0.0

    # -- layout ----------------------------------------------------------------------------
    def layout(self):
        d = self.game.disp
        width = min(d.width - 32, 520)
        x = (d.width - width) // 2
        top = 128
        panel_h = int(clamp((d.ground_y - 36 - top) * 0.36, 96, 150))
        panel = pygame.Rect(x, top, width, panel_h)
        view = pygame.Rect(x, panel.bottom + 8, width, max(60, d.ground_y - 34 - panel.bottom - 8))
        return {'x': x, 'width': width, 'panel': panel, 'view': view,
                'max_scroll': max(0, self.content_h - view.height)}

    def row_ids(self):
        return [obj for kind, obj, _, _ in self.items if kind == 'row']

    def open(self):
        g = self.game
        g.view = 'weather'
        g.restart_streak = g.quick_streak = 0
        wid = g.weather.current
        self.sel = self.row_ids().index(wid) if g.weather.tracker.has(wid) else 0
        self.scroll, self.drag, self.pshown = 0.0, None, None
        self.reveal()
        g.audio.play('swoosh')

    def close(self):
        self.game.view = 'game'
        self.drag = None
        self.game.audio.play('swoosh')

    def reveal(self):
        lay = self.layout()
        for kind, obj, y, h in self.items:
            if kind == 'row' and obj == self.row_ids()[self.sel]:
                if y < self.scroll:
                    self.scroll = y - self.GAP
                elif y + h > self.scroll + lay['view'].height:
                    self.scroll = y + h - lay['view'].height + self.GAP
        self.scroll = clamp(self.scroll, 0, lay['max_scroll'])

    def scroll_by(self, dy):
        self.scroll = clamp(self.scroll + dy, 0, self.layout()['max_scroll'])

    def on_key(self, key):
        n = WEATHER_COUNT
        if key in (K_ESCAPE, K_BACKSPACE, K_t):
            self.close()
        elif key in (K_UP, K_LEFT):
            self.sel = (self.sel - 1) % n
            self.reveal()
            self.game.audio.play('swoosh')
        elif key in (K_DOWN, K_RIGHT):
            self.sel = (self.sel + 1) % n
            self.reveal()
            self.game.audio.play('swoosh')
        elif key == K_PAGEUP:
            self.scroll_by(-200)
        elif key == K_PAGEDOWN:
            self.scroll_by(200)

    def on_click(self, pos):
        g = self.game
        if g.icon_rects()[0].collidepoint(pos):
            self.close()
            return
        lay = self.layout()
        if lay['view'].collidepoint(pos):
            self.drag = (pos[1], self.scroll)
            for kind, obj, y, h in self.items:
                rect = pygame.Rect(lay['view'].x, lay['view'].y + y - int(self.scroll), lay['width'], h)
                if kind == 'row' and rect.collidepoint(pos):
                    self.sel = self.row_ids().index(obj)
                    g.audio.play('swoosh')

    def on_drag(self, pos):
        if self.drag:
            self.scroll = clamp(self.drag[1] - (pos[1] - self.drag[0]), 0, self.layout()['max_scroll'])

    # -- preview -----------------------------------------------------------------------------
    def update(self, dt):
        wid = self.row_ids()[self.sel]
        lay = self.layout()
        size = lay['panel'].inflate(-8, -8).size
        if self.psurf is None or self.psurf.get_size() != size:
            self.psurf = pygame.Surface(size).convert()
            self.pscene.resize(size[0], size[1], size[1] - 18, self.game.assets.ground_w)
            self.pshown = None
        if self.pshown != wid:
            self.pshown = wid
            self.pscene.set_levels({wid: 1.0} if self.game.weather.tracker.has(wid) else {})
            self.pscene.count.clear()
            for p in self.pscene.active:
                self.pscene.free.append(p)
            self.pscene.active, self.pscene.acc = [], {}
            self.pnight = 1.0 if WEATHER[wid].get('night') else 0.0
            self.pscene.night_mix = self.pnight
            self.pscene.warm(8.0)
        self.pscene.update(dt)
        self.pscene.scroll(70 * dt)

    # -- drawing -----------------------------------------------------------------------------
    def draw(self, surface):
        g, f, d = self.game, self.game.font, self.game.disp
        tr = g.weather.tracker
        lay = self.layout()
        surface.blit(g.overlay('dim', (0, 0, 0), 110), (0, 0))
        title = g.fit_text('WEATHER COLLECTION', d.width - 96, 3, gradient=((255, 226, 92), (244, 128, 36)),
                           outline=DARK, shadow=(60, 40, 52))
        surface.blit(title, title.get_rect(center=(d.width // 2, 36)))
        counter = g.fit_text('WEATHER DISCOVERED: %d / %d' % (tr.count, WEATHER_COUNT), d.width - 24, 2, fill=WHITE, outline=DARK)
        surface.blit(counter, counter.get_rect(center=(d.width // 2, 68)))
        chip_w = lay['width'] // 5
        for i, rarity in enumerate(WEATHER_RARITY):
            rect = pygame.Rect(lay['x'] + i * chip_w + 2, 84, chip_w - 4, 30)
            info = WEATHER_RARITY[rarity]
            pygame.draw.rect(surface, DARK, rect, border_radius=6)
            pygame.draw.rect(surface, lerp_color(DARK, info['color'], 0.35), rect.inflate(-4, -4), border_radius=5)
            a = f.render(info['name'], 1, WHITE, outline=DARK)
            b = f.render('%d/%d' % (tr.by_rarity(rarity), len(WEATHER_BY_RARITY[rarity])), 1, (255, 236, 160), outline=DARK)
            surface.blit(a, a.get_rect(midtop=(rect.centerx, rect.y + 5)))
            surface.blit(b, b.get_rect(midbottom=(rect.centerx, rect.bottom - 5)))
        self.draw_preview(surface, lay['panel'])
        view = lay['view']
        self.scroll = clamp(self.scroll, 0, lay['max_scroll'])
        scroll = int(self.scroll)
        surface.set_clip(view.inflate(0, 2))
        selected = self.row_ids()[self.sel]
        for kind, obj, y, h in self.items:
            rect = pygame.Rect(view.x, view.y + y - scroll, view.width, h)
            if rect.bottom < view.top or rect.top > view.bottom:
                continue
            if kind == 'head':
                done, total = tr.by_rarity(obj), len(WEATHER_BY_RARITY[obj])
                g.draw_header_bar(surface, rect, WEATHER_RARITY[obj]['name'], '%d/%d' % (done, total))
            else:
                self.draw_row(surface, rect, obj, obj == selected)
        surface.set_clip(None)
        if lay['max_scroll'] > 0:
            track = pygame.Rect(view.right + 5, view.y, 4, view.height)
            pygame.draw.rect(surface, DARK, track, border_radius=2)
            thumb = max(24, int(view.height * view.height / self.content_h))
            ty = view.y + int((view.height - thumb) * self.scroll / lay['max_scroll'])
            pygame.draw.rect(surface, SAND, (track.x, ty, 4, thumb), border_radius=2)
        hint = f.render('ARROWS TO BROWSE - ESC TO GO BACK', 1, (255, 236, 160), outline=DARK)
        surface.blit(hint, hint.get_rect(center=(d.width // 2, d.ground_y - 18)))

    def draw_row(self, surface, rect, wid, selected):
        g, f = self.game, self.game.font
        d = WEATHER[wid]
        found = g.weather.tracker.has(wid)
        rar = WEATHER_RARITY[d['rarity']]
        pygame.draw.rect(surface, ORANGE if selected else DARK, rect, border_radius=6)
        pygame.draw.rect(surface, SAND if found else (170, 162, 118), rect.inflate(-4, -4), border_radius=5)
        c = (rect.x + 31, rect.centery)
        if found:
            pygame.draw.circle(surface, DARK, c, 21)
            pygame.draw.circle(surface, lerp_color((60, 70, 110), rar['color'], 0.25), c, 19)
            icon = g.weather.icon(wid, 30)
            surface.blit(icon, icon.get_rect(center=c))
        else:
            surface.blit(g.locked_icon, g.locked_icon.get_rect(center=c))
        x = rect.x + 62
        room = rect.right - x - 10
        name = g.fit_text(d['name'] if found else '???', room, 2, fill=WHITE, outline=DARK)
        surface.blit(name, (x, rect.y + 8))
        tag = f.render(rar['name'], 1, rar['color'], outline=DARK)
        surface.blit(tag, (x, rect.y + 31))
        rest = ('DISCOVERED' if found else d['hint'])
        line = f.render(rest, 1, (92, 70, 84) if not found else (84, 120, 76))
        if x + tag.get_width() + 8 + line.get_width() <= rect.right - 8:
            surface.blit(line, (x + tag.get_width() + 8, rect.y + 31))
        else:
            surface.blit(line, (x, rect.y + 41 - 2))

    def draw_preview(self, surface, panel):
        g, f = self.game, self.game.font
        wid = self.row_ids()[self.sel]
        d = WEATHER[wid]
        found = g.weather.tracker.has(wid)
        rar = WEATHER_RARITY[d['rarity']]
        pygame.draw.rect(surface, DARK, panel, border_radius=8)
        inner = panel.inflate(-8, -8)
        if self.psurf is not None:
            ps = self.psurf
            if found:
                kind = 'night' if self.pnight > 0.5 else 'day'
                ps.fill(g.assets.sky[kind])
                tile = g.assets.bg[kind]
                ps.blit(tile, (0, ps.get_height() - 18 - (tile.get_height() - g.assets.ground_h)))
                ps.blit(g.assets.ground, (-int(self.pscene.ground_x), ps.get_height() - 18))
                ps.blit(g.assets.ground, (g.assets.ground_w - int(self.pscene.ground_x), ps.get_height() - 18))
                self.pscene.draw_back(ps)
                self.pscene.draw_front(ps)
            else:
                ps.fill((46, 44, 62))
                for i in range(18):
                    ps.fill((74, 70, 96), ((i * 53) % ps.get_width(), (i * 31) % ps.get_height(), 2, 2))
                q = f.render('?', 6, (120, 112, 140), outline=DARK)
                ps.blit(q, q.get_rect(center=(ps.get_width() // 2, ps.get_height() // 2 - 8)))
            surface.blit(ps, inner)
        strip = pygame.Surface((inner.width, 22), pygame.SRCALPHA)
        strip.fill((0, 0, 0, 150))
        surface.blit(strip, (inner.x, inner.bottom - 22))
        label = g.fit_text(d['name'] if found else '???', inner.width // 2, 2, fill=WHITE, outline=DARK)
        surface.blit(label, label.get_rect(midleft=(inner.x + 8, inner.bottom - 11)))
        tag = f.render(rar['name'] + (' - SEEN' if found else ' - LOCKED'), 1, rar['color'], outline=DARK)
        surface.blit(tag, tag.get_rect(midright=(inner.right - 8, inner.bottom - 11)))
        pygame.draw.rect(surface, lerp_color(DARK, rar['color'], 0.7), panel, 2, border_radius=8)




# ============================================================================
# PLAYER PROFILE - logic (formerly profile_system.py)
# ============================================================================

# -*- coding: utf-8 -*-
"""Happy Bird - Player Profile & Statistics system (logic layer).

This module has NO pygame dependency, so every rule in it can be unit-tested headlessly
(see tests/test_profile_system.py).  The pygame screens live in profile_ui.py and
happy_bird.py only calls the hooks listed at the bottom of this docstring.

Architecture (all of it stored under save.data['profile'], i.e. inside the game's existing
save file - there is no second save system):

    PlayerProfile        facade owned by the Game (game.profile); the hook methods live here
      LevelCurve         XP -> level maths (configurable formula, ranks, titles)
      XPManager          the ONE place XP is awarded; duplicate protection
      StatisticsManager  per-mode lifetime stats, personal records, daily activity
      HistoryManager     capped list of finished runs (+ filter / sort queries)
      AnalyticsManager   chart data derived from the two above (no storage of its own)

HOOKS called by the game (adapted to the game's existing event bus Game.emit):
    on_game_started / on_pipe_passed / on_powerup_collected / on_powerup_used /
    on_shields_changed / on_shield_consumed / on_random_event_started /
    on_random_event_survived / on_weather_changed / on_achievement_unlocked /
    on_secret_page / on_phenomenon / on_hidden_bird / on_star_found /
    on_game_over / on_quit

Definitions (also in the README):
    game started    the first flap of a run
    game completed  a started run that ended with the bird's death (deaths == completed here,
                    because a run only ever ends by dying); a run abandoned by closing the
                    window mid-flight counts as started, not completed
    playtime        seconds spent in the air (Game.run_secs): pauses, menus, the resume
                    countdown and the death animation are NOT counted
    survival time   the same number for one run
"""
import copy
import math
import time

PROFILE_VERSION = 1

# ---------------------------------------------------------------------------
# Tunables: everything you may want to rebalance lives here
# ---------------------------------------------------------------------------
HISTORY_LIMIT = 500           # finished runs kept (oldest are dropped first; lifetime stats are never touched)
DAILY_KEEP_DAYS = 120         # days of "games per day" kept for the activity chart
NAME_MAX = 12
NAME_DEFAULT = 'PLAYER'
NAME_CHARS = frozenset('ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789 -_.!?\'')
FEATURED_MAX = 3              # featured achievement slots on the profile

# XP table. Every value can be changed without touching any other code.
XP = {
    'game_complete': 10,
    'game_min_pipes': 3,                                        # anti-farming: the completion bonus needs 3 pipes ...
    'game_min_secs': 10.0,                                      # ... or 10 s in the air (restart-and-die earns nothing)
    'pipe_milestones': {10: 5, 25: 15, 50: 35, 100: 80},      # once per run each
    'powerup': 2,
    'event_survived': 10,
    'weather_new': 15,                                          # a weather seen for the very first time
    'achievement': {'bronze': 20, 'silver': 40, 'gold': 80, 'platinum': 150},
    'achievement_secret_bonus': 40,                             # extra for a secret achievement
    'secret_page': 25,                                          # each hidden page, once
    'phenomenon': 15,                                           # each hidden phenomenon kind, once
    'hidden_bird': 40,                                          # each hidden bird, once
    'star': 40,                                                 # the hidden star, once
    'new_event': 20,                                            # a random event met for the first time
}

# Level curve: XP needed to go from level L to L+1 is  BASE * min(L, CAP) ** GROWTH  (rounded to 5).
LEVEL_BASE_XP = 25.0
LEVEL_GROWTH = 1.2
LEVEL_COST_CAP = 100          # from level 100 on every level costs the same ("Prestige": no wall)
RANKS = ((1, 'BEGINNER'), (11, 'INTERMEDIATE'), (21, 'ADVANCED'), (36, 'EXPERT'),
         (51, 'MASTER'), (76, 'LEGEND'), (101, 'PRESTIGE'))

# Profile titles. kind 'level' = reached that level; kind 'ach' = that achievement is unlocked.
# A title whose achievement does not exist in the catalog is simply not offered.
TITLES = (
    ('fresh', 'FRESH FEATHERS', 'level', 1),
    ('dodger', 'PIPE DODGER', 'level', 5),
    ('runner', 'SKY RUNNER', 'level', 11),
    ('chaser', 'STORM CHASER', 'level', 21),
    ('veteran', 'VETERAN FLYER', 'level', 36),
    ('master', 'SKY MASTER', 'level', 51),
    ('legend', 'LEGEND OF THE SKY', 'level', 76),
    ('prestige', 'PRESTIGE ASCENDANT', 'level', 101),
    ('weather', 'WEATHER SAGE', 'ach', 'weather_master'),
    ('survivor', 'COSMIC SURVIVOR', 'ach', 'sg_cosmic'),
    ('storm', 'EYE OF THE STORM', 'ach', 'sg_storm'),
    ('observer', 'STAR WATCHER', 'ach', 'sg_observer'),
    ('complete', 'COMPLETIONIST', 'ach', 'completionist'),
)
TIER_ORDER = ('bronze', 'silver', 'gold', 'platinum')

# Personal records: (key, label, number kind).  Scores are kept per mode ('score:<mode>').
RECORDS = (
    ('score', 'HIGHEST SCORE', 'int'),
    ('secs', 'LONGEST SURVIVAL', 'time'),
    ('pipes', 'MOST PIPES IN ONE RUN', 'int'),
    ('powerups', 'MOST POWER-UPS IN ONE RUN', 'int'),
    ('shields_consumed', 'MOST SHIELDS USED IN ONE RUN', 'int'),
    ('events_survived', 'MOST EVENTS SURVIVED IN ONE RUN', 'int'),
    ('clean_streak', 'LONGEST HIT-FREE STREAK', 'int'),
    ('best_combo', 'BEST COMBO', 'int'),
    ('perfects', 'MOST PERFECT PASSES IN ONE RUN', 'int'),
    ('max_shields', 'MOST SHIELDS HELD AT ONCE', 'int'),
)
RECORD_KEYS = tuple(r[0] for r in RECORDS)


# ---------------------------------------------------------------------------
# Small sanitising helpers (a bad field only resets itself)
# ---------------------------------------------------------------------------
def _is_num(v):
    return isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v)


def _pint(v, default=0, lo=0, hi=10 ** 12):
    if not _is_num(v):
        return default
    return max(lo, min(hi, int(v)))


def _float(v, default=0.0, lo=0.0, hi=1e10):
    if not _is_num(v):
        return default
    return max(lo, min(hi, float(v)))


def _ts(v):
    """A timestamp or None."""
    if _is_num(v) and 946684800 <= v <= 4102444800:        # 2000-01-01 .. 2100-01-01
        return float(v)
    return None


def _str(v, default='', maxlen=40):
    return v[:maxlen] if isinstance(v, str) else default


def clean_name(text):
    """Upper-case, only characters the pixel font can draw, trimmed to NAME_MAX; never empty."""
    if not isinstance(text, str):
        return NAME_DEFAULT
    out = ''.join(ch for ch in text.upper() if ch in NAME_CHARS)
    out = ' '.join(out.split())[:NAME_MAX].strip()
    return out or NAME_DEFAULT


def date_key(ts):
    try:
        return time.strftime('%Y-%m-%d', time.localtime(ts))
    except (OSError, OverflowError, ValueError):
        return None


def fmt_date(ts):
    ts = _ts(ts)
    key = date_key(ts) if ts is not None else None
    return key or '-'


def fmt_datetime(ts):
    ts = _ts(ts)
    if ts is None:
        return '-'
    try:
        return time.strftime('%Y-%m-%d %H:%M', time.localtime(ts))
    except (OSError, OverflowError, ValueError):
        return '-'


def fmt_time(secs):
    secs = int(round(max(0.0, float(secs))))
    hours, rest = divmod(secs, 3600)
    minutes, seconds = divmod(rest, 60)
    return '%d:%02d:%02d' % (hours, minutes, seconds) if hours else '%d:%02d' % (minutes, seconds)


def fmt_playtime(secs):
    """Playtime for a card: 1:05:00 (h:mm:ss) or 2:08 (m:ss).  Digits only: the pixel font draws S like 5."""
    secs = int(round(max(0.0, float(secs))))
    hours, rest = divmod(secs, 3600)
    minutes, seconds = divmod(rest, 60)
    if hours:
        return '%d:%02d:%02d' % (hours, minutes, seconds)
    return '%d:%02d' % (minutes, seconds)


def fmt_number(n):
    """12,345 -> '12.3K' style for big counters, plain below 10000."""
    n = int(n)
    if n < 10000:
        return str(n)
    if n < 1000000:
        return '%.1fK' % (n / 1000.0)
    return '%.2fM' % (n / 1000000.0)


# ---------------------------------------------------------------------------
# Level maths
# ---------------------------------------------------------------------------
class LevelCurve:
    """Pure functions: XP <-> level.  Totals are always derived, so level and XP can never disagree."""
    _cum = [0, 0]                          # _cum[L] = total XP needed to REACH level L (index 0 unused)

    @classmethod
    def cost(cls, level):
        """XP needed to go from `level` to `level + 1`."""
        lv = max(1, min(int(level), LEVEL_COST_CAP))
        return max(10, int(round(LEVEL_BASE_XP * (lv ** LEVEL_GROWTH) / 5.0)) * 5)

    @classmethod
    def total_for(cls, level):
        """Total XP at which `level` is reached."""
        level = max(1, int(level))
        while len(cls._cum) <= min(level, LEVEL_COST_CAP + 1):
            n = len(cls._cum)
            cls._cum.append(cls._cum[n - 1] + cls.cost(n - 1))
        if level <= LEVEL_COST_CAP + 1:
            return cls._cum[level]
        return cls._cum[LEVEL_COST_CAP + 1] + (level - LEVEL_COST_CAP - 1) * cls.cost(LEVEL_COST_CAP)

    @classmethod
    def level_for(cls, total_xp):
        total_xp = max(0, int(total_xp))
        top = cls.total_for(LEVEL_COST_CAP + 1)
        if total_xp >= top:
            return LEVEL_COST_CAP + 1 + (total_xp - top) // cls.cost(LEVEL_COST_CAP)
        low, high = 1, LEVEL_COST_CAP + 1               # binary search: highest level whose threshold <= xp
        while low < high:
            mid = (low + high + 1) // 2
            if cls.total_for(mid) <= total_xp:
                low = mid
            else:
                high = mid - 1
        return low

    @classmethod
    def info(cls, total_xp):
        """(level, xp into this level, xp this level needs, fraction 0..1)."""
        level = cls.level_for(total_xp)
        into = max(0, int(total_xp)) - cls.total_for(level)
        need = cls.cost(level)
        return level, into, need, (into / float(need) if need else 1.0)

    @staticmethod
    def rank(level):
        name = RANKS[0][1]
        for start, label in RANKS:
            if level >= start:
                name = label
        return name

    @staticmethod
    def rank_index(level):
        idx = 0
        for i, (start, _) in enumerate(RANKS):
            if level >= start:
                idx = i
        return idx


# ---------------------------------------------------------------------------
# The per-run scratch record (memory only until the run ends)
# ---------------------------------------------------------------------------
class Run:
    def __init__(self, run_id, mode, now, weather=None):
        self.id = run_id
        self.mode = mode
        self.start = now
        self.pipes = 0
        self.powerups = 0
        self.kinds = {}
        self.shields_gained = 0
        self.shields_consumed = 0
        self.max_shields = 0
        self.events_seen = 0
        self.events_survived = 0
        self.weather = []
        self.clean = 0                  # pipes since the last hit (a shield absorbing one resets it)
        self.clean_best = 0
        self.xp_start = 0
        self.xp = 0
        self.finished = False
        if weather:
            self.weather.append(weather)


# ---------------------------------------------------------------------------
# Profile data: defaults + repair
# ---------------------------------------------------------------------------
def empty_mode_stats():
    return {'started': 0, 'games': 0, 'best': 0, 'score_sum': 0, 'scored': 0, 'pipes': 0,
            'playtime': 0.0, 'best_secs': 0.0, 'timed_secs': 0.0, 'timed': 0,
            'powerups': 0, 'shields_gained': 0, 'shields_consumed': 0,
            'events_seen': 0, 'events_survived': 0, 'abandoned': 0}


def default_profile(now=None):
    return {
        'version': PROFILE_VERSION,
        'created': now, 'created_exact': True,
        'name': NAME_DEFAULT, 'avatar': -1, 'title': 'auto', 'featured': [],
        'xp': 0, 'level': 1, 'xp_by': {},
        'claimed': {'ach': [], 'weather': [], 'event': [], 'page': [], 'phen': [], 'bird': [], 'star': []},
        'modes': {}, 'records': {}, 'deaths_by': {}, 'powerups_by_kind': {}, 'daily': {},
        'runs': [], 'next_run': 1, 'ach_times': {},
        'pages_found': [], 'longest_session': 0.0, 'legacy': False,
    }


def _clean_mode_stats(raw):
    out = empty_mode_stats()
    if isinstance(raw, dict):
        for key, default in empty_mode_stats().items():
            if isinstance(default, float):
                out[key] = _float(raw.get(key), default)
            else:
                out[key] = _pint(raw.get(key), default)
    return out


def _clean_run(raw, known_modes=None):
    """One history record, or None when it is not usable."""
    if not isinstance(raw, dict):
        return None
    rid = _pint(raw.get('id'), 0)
    mode = _str(raw.get('mode'), '', 24)
    if rid <= 0 or not mode:
        return None
    out = {'id': rid, 'ts': _ts(raw.get('ts')), 'mode': mode,
           'score': _pint(raw.get('score')), 'pipes': _pint(raw.get('pipes')),
           'secs': _float(raw.get('secs')), 'powerups': _pint(raw.get('powerups')),
           'shields': _pint(raw.get('shields')), 'events': _pint(raw.get('events')),
           'survived': _pint(raw.get('survived')), 'xp': _pint(raw.get('xp')),
           'combo': _pint(raw.get('combo')), 'perfects': _pint(raw.get('perfects')),
           'reason': _str(raw.get('reason'), '', 24)}
    weather = raw.get('weather')
    out['weather'] = [w for w in weather[:20] if isinstance(w, str) and len(w) <= 24] if isinstance(weather, list) else []
    rec = raw.get('rec')
    out['rec'] = [r for r in rec[:16] if isinstance(r, str) and len(r) <= 40] if isinstance(rec, list) else []
    kinds = raw.get('kinds')
    out['kinds'] = ({k: _pint(v) for k, v in list(kinds.items())[:12] if isinstance(k, str) and _is_num(v)}
                    if isinstance(kinds, dict) else {})
    return out


def clean_profile(raw, now=None):
    """Return a fully valid profile dict built from whatever was in the save (None / garbage / old format)."""
    base = default_profile(now)
    if not isinstance(raw, dict):
        return base
    out = base
    out['created'] = _ts(raw.get('created')) or now
    out['created_exact'] = bool(raw.get('created_exact', True))
    out['name'] = clean_name(raw.get('name', NAME_DEFAULT))
    out['avatar'] = _pint(raw.get('avatar'), -1, lo=-1, hi=99)
    out['title'] = _str(raw.get('title'), 'auto', 24) or 'auto'
    feat = raw.get('featured')
    out['featured'] = ([k for k in feat if isinstance(k, str) and len(k) <= 40][:FEATURED_MAX]
                       if isinstance(feat, list) else [])
    out['xp'] = _pint(raw.get('xp'), 0)
    if 'xp' not in raw and _pint(raw.get('level'), 1) > 1:                 # a hand-edited file with a level only
        out['xp'] = LevelCurve.total_for(_pint(raw.get('level'), 1, lo=1, hi=100000))
    out['level'] = LevelCurve.level_for(out['xp'])                         # derived: can never disagree
    xp_by = raw.get('xp_by')
    out['xp_by'] = ({k: _pint(v) for k, v in xp_by.items() if isinstance(k, str) and _is_num(v)}
                    if isinstance(xp_by, dict) else {})
    claimed = raw.get('claimed')
    for bucket in out['claimed']:
        values = claimed.get(bucket) if isinstance(claimed, dict) else None
        if isinstance(values, list):
            seen = []
            for v in values[:2000]:
                if isinstance(v, str) and len(v) <= 60 and v not in seen:
                    seen.append(v)
            out['claimed'][bucket] = seen
    modes = raw.get('modes')
    if isinstance(modes, dict):
        for mid, stats in modes.items():
            if isinstance(mid, str) and 0 < len(mid) <= 24:
                out['modes'][mid] = _clean_mode_stats(stats)
    records = raw.get('records')
    if isinstance(records, dict):
        for key, rec in records.items():
            if isinstance(key, str) and isinstance(rec, dict) and _is_num(rec.get('value')) and rec.get('value') > 0:
                out['records'][key] = {'value': float(rec['value']) if isinstance(rec['value'], float) else int(rec['value']),
                                       'date': _ts(rec.get('date')), 'mode': _str(rec.get('mode'), '', 24),
                                       'run': _pint(rec.get('run'), 0)}
    for field in ('deaths_by', 'powerups_by_kind'):
        data = raw.get(field)
        if isinstance(data, dict):
            out[field] = {k: _pint(v) for k, v in list(data.items())[:40] if isinstance(k, str) and _is_num(v)}
    daily = raw.get('daily')
    if isinstance(daily, dict):
        out['daily'] = {k: _pint(v) for k, v in daily.items()
                        if isinstance(k, str) and len(k) == 10 and k[4] == '-' and _is_num(v)}
    runs = raw.get('runs')
    if isinstance(runs, list):
        seen_ids = set()
        for r in runs[:HISTORY_LIMIT * 4]:                  # a huge file is trimmed, never trusted
            clean = _clean_run(r)
            if clean and clean['id'] not in seen_ids:
                seen_ids.add(clean['id'])
                out['runs'].append(clean)
        out['runs'].sort(key=lambda r: r['id'], reverse=True)
        del out['runs'][HISTORY_LIMIT:]
    highest = max([r['id'] for r in out['runs']] + [0])
    out['next_run'] = max(_pint(raw.get('next_run'), 1, lo=1), highest + 1)
    times = raw.get('ach_times')
    if isinstance(times, dict):
        out['ach_times'] = {k: _ts(v) for k, v in times.items() if isinstance(k, str) and _ts(v) is not None}
    pages = raw.get('pages_found')
    if isinstance(pages, list):
        out['pages_found'] = [p for p in pages[:60] if isinstance(p, str)]
    out['longest_session'] = _float(raw.get('longest_session'))
    out['legacy'] = bool(raw.get('legacy', False))
    return out


# ---------------------------------------------------------------------------
# XP
# ---------------------------------------------------------------------------
class XPManager:
    """The single place XP is awarded.  Duplicate protection:
         permanent one-time rewards -> keyed in data['claimed'][bucket] (saved)
         per-run rewards            -> keyed by (run id, what) in memory; a new run has a new id
       Level is derived from total XP, so a restart can never restore a wrong level."""

    def __init__(self, profile):
        self.profile = profile
        self.run_claims = set()
        self.pending = []                  # level-ups waiting for the UI: dicts from/to/titles
        self.recording_run = None          # the Run that XP is credited to (None between runs)
        self.last_record = None            # the history record of the run that just ended

    @property
    def data(self):
        return self.profile.data

    # -- core --------------------------------------------------------------------------
    def _add(self, amount, reason):
        amount = int(amount)
        if amount <= 0:
            return 0
        d = self.data
        old_level = d['level']
        d['xp'] = min(10 ** 12, d['xp'] + amount)
        d['xp_by'][reason] = d['xp_by'].get(reason, 0) + amount
        d['level'] = LevelCurve.level_for(d['xp'])
        if self.recording_run is not None:
            self.recording_run.xp += amount
        elif self.last_record is not None:                 # earned right after the crash (an achievement)
            self.last_record['xp'] += amount
        if d['level'] > old_level:
            self.pending.append({'from': old_level, 'to': d['level'],
                                 'titles': self.profile.titles_gained(old_level, d['level'])})
            self.profile.durable = True
        self.profile.touch()
        return amount

    def award_once(self, bucket, ident, amount, reason):
        """A permanent one-time reward (an achievement, a discovery).  Returns the XP given (0 = already claimed)."""
        claimed = self.data['claimed'].setdefault(bucket, [])
        if ident in claimed:
            return 0
        claimed.append(ident)
        return self._add(amount, reason)

    def award_run(self, ident, amount, reason):
        """A reward that can happen once per (run, ident).  Needs a live run."""
        run = self.recording_run
        if run is None or run.finished:
            return 0
        key = (run.id, ident)
        if key in self.run_claims:
            return 0
        self.run_claims.add(key)
        return self._add(amount, reason)

    def award(self, amount, reason):
        """An unconditional reward the caller already de-duplicated (the run-complete bonus)."""
        return self._add(amount, reason)

    def reset_run_claims(self):
        self.run_claims = set()

    def take_levelups(self):
        out, self.pending = self.pending, []
        return out


# ---------------------------------------------------------------------------
# Statistics
# ---------------------------------------------------------------------------
class StatisticsManager:
    def __init__(self, profile):
        self.profile = profile

    @property
    def data(self):
        return self.profile.data

    def mode(self, mode_id):
        """Stats of one mode, created on first use: a brand-new mode needs no registration."""
        modes = self.data['modes']
        if mode_id not in modes:
            modes[mode_id] = empty_mode_stats()
        return modes[mode_id]

    def totals(self):
        """Lifetime totals, always summed from the per-mode stats (nothing separate to drift)."""
        t = empty_mode_stats()
        t['best'] = 0
        for stats in self.data['modes'].values():
            for key, value in stats.items():
                if key in ('best', 'best_secs'):
                    t[key] = max(t[key], value)
                else:
                    t[key] += value
        t['deaths'] = t['games']
        t['avg_score'] = (t['score_sum'] / float(t['scored'])) if t['scored'] else None
        t['avg_duration'] = (t['timed_secs'] / float(t['timed'])) if t['timed'] else None
        t['avg_pipes'] = (t['pipes'] / float(t['games'])) if t['games'] else None
        return t

    def mode_summary(self, mode_id):
        s = dict(self.mode(mode_id))
        s['avg_score'] = (s['score_sum'] / float(s['scored'])) if s['scored'] else None
        s['avg_duration'] = (s['timed_secs'] / float(s['timed'])) if s['timed'] else None
        s['avg_pipes'] = (s['pipes'] / float(s['games'])) if s['games'] else None
        return s

    def check_records(self, run, run_id, now):
        """Compare a finished run with every personal record.  Returns the keys that were beaten
        (a first-ever value is stored but is not announced as a 'new record')."""
        broken = []
        values = {'score': run['score'], 'secs': run['secs'], 'pipes': run['pipes'], 'powerups': run['powerups'],
                  'shields_consumed': run['shields'], 'events_survived': run['survived'],
                  'clean_streak': run['clean_streak'], 'best_combo': run['combo'], 'perfects': run['perfects'],
                  'max_shields': run['max_shields']}
        records = self.data['records']
        for key, value in values.items():
            if key == 'secs':
                value = round(float(value), 1)
            slot = 'score:' + run['mode'] if key == 'score' else key
            if not value or value <= 0:
                continue
            old = records.get(slot)
            if old is None or value > old['value']:
                records[slot] = {'value': value, 'date': now, 'mode': run['mode'], 'run': run_id}
                if old is not None and old['value'] > 0:
                    broken.append(slot)
        return broken

    def record_rows(self, modes):
        """[(label, display value, date text, mode id)] for the Personal Records section.
        `modes` is [(id, name)]; scores get one row per mode that has a score record."""
        rows = []
        records = self.data['records']
        for key, label, kind in RECORDS:
            if key == 'score':
                for mid, name in modes:
                    rec = records.get('score:' + mid)
                    if rec:
                        rows.append(('%s (%s)' % (label, name), str(int(rec['value'])), fmt_date(rec['date']), mid, 'score:' + mid))
                continue
            rec = records.get(key)
            if rec:
                text = fmt_time(rec['value']) if kind == 'time' else str(int(rec['value']))
                rows.append((label, text, fmt_date(rec['date']), rec['mode'], key))
        return rows


# ---------------------------------------------------------------------------
# History
# ---------------------------------------------------------------------------
class HistoryManager:
    def __init__(self, profile):
        self.profile = profile

    @property
    def runs(self):
        return self.profile.data['runs']

    def add(self, record):
        runs = self.runs
        runs.insert(0, record)
        self.trim()

    def trim(self, limit=None):
        """Drop the oldest records beyond the limit.  Touches nothing but the run list."""
        limit = HISTORY_LIMIT if limit is None else limit
        if len(self.runs) > limit:
            del self.runs[limit:]

    def query(self, mode=None, sort='date', descending=True):
        """A new list of (references to) run records."""
        items = [r for r in self.runs if mode is None or r['mode'] == mode]
        if sort == 'score':
            items.sort(key=lambda r: (r['score'], r['id']), reverse=descending)
        else:
            items.sort(key=lambda r: r['id'], reverse=descending)
        return items

    def find(self, run_id):
        for r in self.runs:
            if r['id'] == run_id:
                return r
        return None


# ---------------------------------------------------------------------------
# Analytics (pure functions of the data above)
# ---------------------------------------------------------------------------
class AnalyticsManager:
    def __init__(self, profile):
        self.profile = profile

    def score_series(self, count, mode):
        """Scores of the last `count` runs of one mode, oldest first.  Modes are never mixed:
        Classic counts pipes, Power-Up counts points."""
        runs = [r for r in self.profile.data['runs'] if r['mode'] == mode][:count]
        return [r['score'] for r in reversed(runs)]

    def playtime_by_mode(self, modes):
        stats = self.profile.data['modes']
        return [(mid, name, stats[mid]['playtime']) for mid, name in modes
                if mid in stats and stats[mid]['playtime'] > 0]

    def daily_activity(self, days=14, today=None):
        """[(label 'MM-DD', games)] for the last `days` days, oldest first (zeros included)."""
        today = time.time() if today is None else today
        daily = self.profile.data['daily']
        out = []
        for i in range(days - 1, -1, -1):
            key = date_key(today - i * 86400)
            out.append((key[5:] if key else '?', daily.get(key, 0) if key else 0))
        return out

    def powerup_usage(self, names):
        data = self.profile.data['powerups_by_kind']
        rows = [(kind, names.get(kind, kind.upper()), n) for kind, n in data.items() if n > 0]
        rows.sort(key=lambda r: (-r[2], r[0]))
        return rows

    def death_reasons(self):
        rows = [(k, n) for k, n in self.profile.data['deaths_by'].items() if n > 0]
        rows.sort(key=lambda r: (-r[1], r[0]))
        return rows


# ---------------------------------------------------------------------------
# The facade
# ---------------------------------------------------------------------------
class PlayerProfile:
    """game.profile.  `save` needs .data (dict) and .set(durable=False).  `catalog` and `live`
    are small adapters built by the game (see happy_bird.build_profile_catalog) so this module
    knows nothing about the game's classes."""

    def __init__(self, save, catalog, live, legacy=None, now=None, clock=time.time):
        self.save = save
        self.catalog = catalog
        self.live = live
        self.clock = clock
        now = clock() if now is None else now
        fresh = bool(getattr(save, 'fresh', False))
        self.data = clean_profile(save.data.get('profile'), now)
        had_profile = isinstance(save.data.get('profile'), dict) and bool(save.data['profile'])
        if not had_profile:
            self.data['created'] = now
            self.data['created_exact'] = fresh
        save.data['profile'] = self.data
        self.rev = 0                       # bumped on every change: the UI caches against it
        self.dirty = False
        self.durable = False
        self.run = None
        self.session_play = 0.0
        self.xp = XPManager(self)
        self.stats = StatisticsManager(self)
        self.history = HistoryManager(self)
        self.analytics = AnalyticsManager(self)
        for mid, _name, _extras in catalog.get('modes', ()):
            self.stats.mode(mid)
        if not self.data['legacy']:
            self._seed_legacy(legacy or {})
        self.sync_achievements()
        self.flush(durable=True)

    # -- plumbing ---------------------------------------------------------------------------
    def touch(self):
        self.rev += 1
        self.dirty = True

    def flush(self, durable=False):
        """Write the save file if anything changed (the save holds this very dict)."""
        if self.dirty or durable:
            self.save.set(durable=durable or self.durable)
            self.dirty = self.durable = False

    def mode_list(self):
        return [(mid, name) for mid, name, _ in self.catalog.get('modes', ())]

    def mode_extras(self, mode_id):
        for mid, _name, extras in self.catalog.get('modes', ()):
            if mid == mode_id:
                return tuple(extras)
        return ()

    # -- migration from the pre-profile save -------------------------------------------------------
    def _seed_legacy(self, legacy):
        """Credit what the old save PROVES (best scores, pipes, playtime, power-ups, events) - once.
        Nothing is estimated: a value the old save does not contain stays at zero / unknown."""
        d = self.data
        for mid, old in (legacy.get('modes') or {}).items():
            stats = self.stats.mode(mid)
            for key in ('best', 'games', 'pipes', 'powerups', 'shields_consumed', 'events_seen'):
                if _pint(old.get(key)) > stats[key]:
                    stats[key] = _pint(old.get(key))
            stats['started'] = max(stats['started'], stats['games'])
            stats['playtime'] = max(stats['playtime'], _float(old.get('playtime')))
            stats['best_secs'] = max(stats['best_secs'], _float(old.get('best_secs')))
            if stats['best'] > 0 and ('score:' + mid) not in d['records']:
                d['records']['score:' + mid] = {'value': stats['best'], 'date': None, 'mode': mid, 'run': 0}
            if stats['best_secs'] > 0 and (not d['records'].get('secs') or d['records']['secs']['value'] < stats['best_secs']):
                d['records']['secs'] = {'value': round(stats['best_secs'], 1), 'date': None, 'mode': mid, 'run': 0}
            combo = _pint(old.get('best_combo'))
            if combo > 0 and (not d['records'].get('best_combo') or d['records']['best_combo']['value'] < combo):
                d['records']['best_combo'] = {'value': combo, 'date': None, 'mode': mid, 'run': 0}
        for kind, n in (legacy.get('powerups_by_kind') or {}).items():
            if _pint(n) > d['powerups_by_kind'].get(kind, 0):
                d['powerups_by_kind'][kind] = _pint(n)
        d['legacy'] = True
        self.touch()

    def sync_achievements(self):
        """Grant XP for every unlocked achievement that has not paid out yet (also the one-time credit
        for achievements earned before this update).  Safe to call any number of times."""
        info = self.catalog.get('achievements', {})
        for key in self.live['achievements_done']():
            if key in info:
                self._pay_achievement(key, info[key])

    def _pay_achievement(self, key, info):
        amount = XP['achievement'].get(info.get('tier'), 20)
        if info.get('secret'):
            amount += XP['achievement_secret_bonus']
        return self.xp.award_once('ach', key, amount, 'achievements')

    # -- identity / customisation ------------------------------------------------------------------
    def set_name(self, text):
        self.data['name'] = clean_name(text)
        self.touch()

    def set_avatar(self, index):
        self.data['avatar'] = _pint(index, -1, lo=-1, hi=99)
        self.touch()

    def set_title(self, title_id):
        self.data['title'] = title_id if title_id == 'auto' or title_id in dict((t[0], 1) for t in TITLES) else 'auto'
        self.touch()

    def set_featured(self, slot, key):
        """Put an achievement key into one of the featured slots ('' / None empties it)."""
        feat = (list(self.data['featured']) + [''] * FEATURED_MAX)[:FEATURED_MAX]
        if 0 <= slot < FEATURED_MAX:
            valid = bool(key) and key in self.catalog.get('achievements', {})
            feat[slot] = key if valid else ''
        self.data['featured'] = feat                                    # '' = empty slot, order kept
        self.touch()

    def featured(self):
        """Featured achievement keys that are really unlocked (empty slots dropped)."""
        done = set(self.live['achievements_done']())
        return [k for k in self.data['featured'] if k and k in done]

    def available_titles(self):
        done = set(self.live['achievements_done']())
        level = self.data['level']
        out = []
        for tid, name, kind, req in TITLES:
            if kind == 'level' and level >= req:
                out.append((tid, name))
            elif kind == 'ach' and req in self.catalog.get('achievements', {}) and req in done:
                out.append((tid, name))
        return out

    def titles_gained(self, old_level, new_level):
        return [name for _tid, name, kind, req in TITLES if kind == 'level' and old_level < req <= new_level]

    def current_title(self):
        avail = self.available_titles()
        ids = [t[0] for t in avail]
        if self.data['title'] in ids:
            return dict(avail)[self.data['title']]
        levels = [t for t in avail if any(x[0] == t[0] and x[2] == 'level' for x in TITLES)]
        return (levels[-1] if levels else avail[0])[1] if avail else ''

    def level_info(self):
        return LevelCurve.info(self.data['xp'])

    # -- hook helpers ---------------------------------------------------------------------------------
    def _run_ok(self):
        return self.run is not None and not self.run.finished

    # -- hooks ----------------------------------------------------------------------------------------
    def on_game_started(self, mode_id, weather=None, now=None):
        if self._run_ok():                                            # never leave an unfinished run behind
            self.abandon_run(self.run.pipes, 0.0)
        now = self.clock() if now is None else now
        d = self.data
        rid = d['next_run']
        d['next_run'] = rid + 1
        self.run = Run(rid, mode_id, now, weather)
        self.run.xp_start = d['xp']
        self.xp.recording_run = self.run
        self.xp.last_record = None
        self.xp.reset_run_claims()
        self.stats.mode(mode_id)['started'] += 1
        self.touch()
        return rid

    def on_pipe_passed(self):
        if not self._run_ok():
            return
        run = self.run
        run.pipes += 1
        run.clean += 1
        run.clean_best = max(run.clean_best, run.clean)
        reward = XP['pipe_milestones'].get(run.pipes)
        if reward:
            self.xp.award_run('pipes%d' % run.pipes, reward, 'pipes')

    def on_powerup_collected(self):
        if not self._run_ok():
            return
        self.run.powerups += 1
        self.xp.award_run('pu%d' % self.run.powerups, XP['powerup'], 'powerups')

    def on_powerup_used(self, kind):
        if not self._run_ok() or not isinstance(kind, str):
            return
        self.run.kinds[kind] = self.run.kinds.get(kind, 0) + 1
        by = self.data['powerups_by_kind']
        by[kind] = by.get(kind, 0) + 1
        if kind == 'shield':
            self.run.shields_gained += 1
        self.touch()

    def on_shields_changed(self, count):
        if self._run_ok():
            self.run.max_shields = max(self.run.max_shields, _pint(count))

    def on_shield_consumed(self):
        if self._run_ok():
            self.run.shields_consumed += 1
            self.run.clean = 0

    def on_random_event_started(self, eid, first=False):
        if not self._run_ok():
            return
        self.run.events_seen += 1
        if first and isinstance(eid, str):
            self.xp.award_once('event', eid, XP['new_event'], 'discoveries')

    def on_random_event_survived(self, eid):
        if not self._run_ok():
            return
        self.run.events_survived += 1
        self.xp.award_run('ev%d' % self.run.events_survived, XP['event_survived'], 'events')

    def on_weather_changed(self, wid, first):
        if self._run_ok() and isinstance(wid, str) and wid not in self.run.weather:
            self.run.weather.append(wid)
        if first and isinstance(wid, str):
            self.xp.award_once('weather', wid, XP['weather_new'], 'discoveries')

    def on_achievement_unlocked(self, key):
        info = self.catalog.get('achievements', {}).get(key)
        if info is None:
            return
        paid = self._pay_achievement(key, info)
        if key not in self.data['ach_times']:
            self.data['ach_times'][key] = self.clock()
            self.touch()
        return paid

    def on_secret_page(self, page):
        if isinstance(page, str):
            if page not in self.data['pages_found']:
                self.data['pages_found'].append(page)
                self.touch()
            self.xp.award_once('page', page, XP['secret_page'], 'discoveries')

    def on_phenomenon(self, kind):
        if isinstance(kind, str):
            self.xp.award_once('phen', kind, XP['phenomenon'], 'discoveries')

    def on_hidden_bird(self, which):
        if isinstance(which, str):
            self.xp.award_once('bird', which, XP['hidden_bird'], 'discoveries')

    def on_star_found(self):
        self.xp.award_once('star', 'star', XP['star'], 'discoveries')

    # -- end of a run ---------------------------------------------------------------------------------------
    def abandon_run(self, pipes, secs):
        """The player quit in the middle of a run: it counts as started, its real flying time and pipes
        count as lifetime totals, but it is not a finished game (no score, no history, no records)."""
        run = self.run
        if run is None or run.finished:
            return
        run.finished = True
        stats = self.stats.mode(run.mode)
        stats['abandoned'] += 1
        stats['playtime'] += max(0.0, float(secs))
        stats['pipes'] += max(run.pipes, _pint(pipes))
        self.session_play += max(0.0, float(secs))
        self.data['longest_session'] = max(self.data['longest_session'], self.session_play)
        self.xp.recording_run = None
        self.touch()

    def on_game_over(self, score, secs, reason='', combo=0, perfects=0, pipes=None, now=None):
        """The bird died.  Returns the history record (or None when no run was active)."""
        run = self.run
        if run is None or run.finished:
            return None
        run.finished = True
        now = self.clock() if now is None else now
        d = self.data
        secs = max(0.0, float(secs))
        pipes = run.pipes if pipes is None else max(run.pipes, _pint(pipes))
        score = _pint(score)
        reason = (reason if isinstance(reason, str) else str(reason))[:24] or 'unknown'
        if pipes >= XP['game_min_pipes'] or secs >= XP['game_min_secs']:
            self.xp.award(XP['game_complete'], 'games')
        stats = self.stats.mode(run.mode)
        stats['games'] += 1
        stats['scored'] += 1
        stats['timed'] += 1
        stats['score_sum'] += score
        stats['best'] = max(stats['best'], score)
        stats['pipes'] += pipes
        stats['playtime'] += secs
        stats['timed_secs'] += secs
        stats['best_secs'] = max(stats['best_secs'], secs)
        stats['powerups'] += run.powerups
        stats['shields_gained'] += run.shields_gained
        stats['shields_consumed'] += run.shields_consumed
        stats['events_seen'] += run.events_seen
        stats['events_survived'] += run.events_survived
        d['deaths_by'][reason] = d['deaths_by'].get(reason, 0) + 1
        day = date_key(now)
        if day:
            d['daily'][day] = d['daily'].get(day, 0) + 1
            if len(d['daily']) > DAILY_KEEP_DAYS:
                for old in sorted(d['daily'])[:len(d['daily']) - DAILY_KEEP_DAYS]:
                    del d['daily'][old]
        self.session_play += secs
        d['longest_session'] = max(d['longest_session'], self.session_play)
        record = {'id': run.id, 'ts': now, 'mode': run.mode, 'score': score, 'pipes': pipes,
                  'secs': round(secs, 1), 'powerups': run.powerups, 'shields': run.shields_consumed,
                  'events': run.events_seen, 'survived': run.events_survived, 'xp': 0,
                  'combo': _pint(combo), 'perfects': _pint(perfects), 'reason': reason,
                  'weather': list(run.weather), 'kinds': dict(run.kinds), 'rec': []}
        probe = dict(record, clean_streak=run.clean_best, max_shields=run.max_shields)
        record['rec'] = self.stats.check_records(probe, run.id, now)
        record['xp'] = run.xp                                           # everything earned since the first flap
        self.history.add(record)
        self.xp.recording_run = None
        self.xp.last_record = record            # an achievement unlocked a moment later still lands in this run
        self.touch()
        self.durable = True
        return record

    def on_quit(self, run_secs=0.0, pipes=0):
        if self._run_ok():
            self.abandon_run(pipes, run_secs)
        self.flush(durable=True)

    # -- reading ---------------------------------------------------------------------------------------------
    def summary(self):
        d = self.data
        t = self.stats.totals()
        level, into, need, frac = self.level_info()
        return {'name': d['name'], 'level': level, 'xp': d['xp'], 'into': into, 'need': need, 'frac': frac,
                'rank': LevelCurve.rank(level), 'title': self.current_title(), 'totals': t,
                'created': d['created'], 'created_exact': d['created_exact']}

    def achievement_summary(self):
        info = self.catalog.get('achievements', {})
        done = [k for k in self.live['achievements_done']() if k in info]
        total = len(info)
        rank = {t: i for i, t in enumerate(TIER_ORDER)}
        rarest = None
        for key in done:
            a = info[key]
            score = (rank.get(a['tier'], 0), 1 if a.get('secret') else 0)
            if rarest is None or score >= rarest[0]:                    # ties: the later unlock wins
                rarest = (score, key)
        by_tier = {t: [0, 0] for t in TIER_ORDER}
        for key, a in info.items():
            slot = by_tier.setdefault(a['tier'], [0, 0])
            slot[1] += 1
            if key in done:
                slot[0] += 1
        return {'done': len(done), 'total': total, 'percent': (100.0 * len(done) / total) if total else 0.0,
                'rarest': rarest[1] if rarest else None, 'latest': done[-1] if done else None,
                'by_tier': by_tier, 'xp_ach': self.data['xp_by'].get('achievements', 0)}

    def discovery_summary(self):
        """Collection progress taken from the REAL registered content of this build."""
        cat = self.catalog
        out = []
        weather = cat.get('weather', {})
        if weather:
            found = self.live['weather_found']()
            out.append(self._category('weather', 'WEATHER', weather, found))
        events = cat.get('events', {})
        if events:
            counts = self.live['event_counts']()
            out.append(self._category('events', 'RANDOM EVENTS', events, {k for k, v in counts.items() if v}))
        phen = cat.get('phenomena', [])
        if phen:
            seen = set(self.live['phenomena_seen']())
            out.append({'id': 'phenomena', 'label': 'HIDDEN PHENOMENA', 'found': len([p for p in phen if p in seen]),
                        'total': len(phen), 'rarity': {}, 'items': None})
        birds = cat.get('hidden_birds', [])
        if birds:
            got = set(self.live['hidden_found']())
            out.append({'id': 'birds', 'label': 'HIDDEN BIRDS', 'found': len([b for b in birds if b in got]),
                        'total': len(birds), 'rarity': {}, 'items': None})
        pages = cat.get('pages', [])
        if pages:
            seen = set(self.data['pages_found'])
            out.append({'id': 'pages', 'label': 'SECRET PAGES', 'found': len([p for p in pages if p in seen]),
                        'total': len(pages), 'rarity': {}, 'items': None, 'note': 'COUNTED SINCE THE PROFILE UPDATE'})
        return out

    @staticmethod
    def _category(cid, label, registry, found):
        rarity = {}
        items = []
        for key, info in registry.items():
            slot = rarity.setdefault(info.get('rarity', ''), [0, 0])
            slot[1] += 1
            is_found = key in found
            if is_found:
                slot[0] += 1
            items.append((key, info.get('name', key.upper()), info.get('rarity', ''), is_found))
        return {'id': cid, 'label': label, 'found': sum(1 for i in items if i[3]), 'total': len(items),
                'rarity': rarity, 'items': items}

    def total_discoveries(self):
        return sum(c['found'] for c in self.discovery_summary())


# ============================================================================
# PLAYER PROFILE - screens (formerly profile_ui.py)
# ============================================================================

# -*- coding: utf-8 -*-
"""Happy Bird - the Player Profile screens (pygame).

Everything here only READS the profile (profile_system.PlayerProfile) and the game; the one thing it
writes is the player's own customisation (name, avatar, title, featured achievements) through the
profile's setters.  Layout is recomputed from the window size every frame, pages are rendered once
into cached surfaces (see ProfileScreen._get_page) so text is not re-drawn pixel by pixel per frame.

The module does not import happy_bird (that would load the game twice); it receives the game object.
"""
import math

import pygame
from pygame.locals import (K_BACKSPACE, K_DOWN, K_END, K_ESCAPE, K_HOME, K_KP_ENTER, K_LEFT, K_PAGEDOWN,
                           K_PAGEUP, K_RETURN, K_RIGHT, K_TAB, K_UP, K_u, KMOD_SHIFT, K_1, K_f, K_r, K_s)


PU_WHITE = (255, 255, 255)
PU_DARK = (84, 56, 71)
PU_ORANGE = (252, 121, 67)
PU_SAND = (222, 216, 149)
SAND_LOCK = (170, 162, 118)
MAUVE = (104, 78, 92)
GOLD = (255, 226, 92)
GREEN_TXT = (84, 120, 76)
HEADER = (120, 96, 110)
STRIPE = (210, 203, 136)
HOT = (255, 236, 160)
RANK_COLORS = {'BEGINNER': (122, 206, 112), 'INTERMEDIATE': (92, 176, 255), 'ADVANCED': (192, 124, 255),
               'EXPERT': (255, 192, 60), 'MASTER': (255, 104, 190), 'LEGEND': (255, 226, 92),
               'PRESTIGE': (120, 240, 255)}
RARITY_COLORS = {'basic': (122, 206, 112), 'common': (92, 176, 255), 'special': (192, 124, 255),
                 'rare': (255, 192, 60), 'epic': (192, 124, 255), 'legendary': (255, 104, 190),
                 'secret': (255, 104, 190)}
TIER_COLORS = {'bronze': (205, 127, 50), 'silver': (186, 192, 204), 'gold': (240, 190, 40), 'platinum': (150, 222, 238)}

TABS = (('overview', 'OVERVIEW', 'OVERVIEW'), ('stats', 'STATS', 'STATISTICS'), ('modes', 'MODES', 'GAME MODES'),
        ('history', 'HISTORY', 'HISTORY'), ('awards', 'AWARDS', 'ACHIEVEMENTS'), ('discover', 'DISCOVER', 'DISCOVERIES'))
PAGE_MAX_H = 3000
SCORE_RANGES = (10, 25, 50)
DEATH_LABELS = {'ground': 'HIT THE GROUND', 'pipe': 'HIT A PIPE'}
PU_ROW_H = 44                     # one run in the history list
BANNER_TIME = 3.4


def PU_clamp(v, lo, hi):
    return lo if v < lo else hi if v > hi else v


def PU_lerp(a, b, t):
    return a + (b - a) * t


def mix(a, b, t):
    return tuple(int(a[i] + (b[i] - a[i]) * t) for i in range(3))


def PU_ease_out_cubic(t):
    return 1 - (1 - t) ** 3


def PU_ease_out_back(t):
    c1 = 1.70158
    c3 = c1 + 1
    return 1 + c3 * (t - 1) ** 3 + c1 * (t - 1) ** 2


class Ctx:
    """A page being drawn: target surface, usable width, the next free y and the clickable spots."""

    def __init__(self, surface, width):
        self.s, self.w, self.y, self.hot = surface, width, 0, []


class ProfileScreen:
    def __init__(self, game):
        self.g = game
        self.p = game.profile
        self.tab = 0
        self.prev_tab = 0
        self.anim = 1.0
        self.scroll = {t[0]: 0.0 for t in TABS}
        self.drag = None
        self.pages = {}                      # tab id -> (key, surface, hotspots)
        self.hover_tab = -1
        self.score_n = 25
        self.score_mode = None
        self.hist_sort, self.hist_desc, self.hist_mode = 'date', True, None
        self.hist_sel, self.hist_scroll = 0, 0.0
        self.detail = None                   # run id shown in the detail panel
        self.edit = None                     # dict while the edit panel is open
        self.row_cache = {}
        self.list_cache = None               # (key, runs)
        self.banner = None                   # level-up banner being shown
        self.banner_parts = []
        self.t = 0.0
        self.last_size = None

    # ------------------------------------------------------------------------------------------
    # life cycle
    # ------------------------------------------------------------------------------------------
    @property
    def typing(self):
        return bool(self.edit and self.edit.get('typing'))

    @property
    def banner_active(self):
        return self.banner is not None

    def open(self, tab=None):
        g = self.g
        g.view = 'profile'
        g.restart_streak = g.quick_streak = 0
        self.edit = self.detail = self.drag = None
        if tab is not None:
            self.set_tab(self.tab_index(tab), sound=False)
        if self.score_mode is None:
            self.score_mode = g.mode.id
        g.audio.play('swoosh')

    def close(self):
        g = self.g
        self.edit = self.detail = self.drag = None
        g.view = 'game'
        self.p.flush()
        g.audio.play('swoosh')

    @staticmethod
    def tab_index(name):
        for i, t in enumerate(TABS):
            if t[0] == name:
                return i
        return 0

    def set_tab(self, index, sound=True):
        index %= len(TABS)
        if index != self.tab:
            self.prev_tab = self.tab
            self.tab = index
            self.anim = 0.0
            self.detail = None
            if sound:
                self.g.audio.play('swoosh')

    # ------------------------------------------------------------------------------------------
    # layout
    # ------------------------------------------------------------------------------------------
    def layout(self):
        d = self.g.disp
        width = min(d.width - 24, 640)
        x = (d.width - width) // 2
        tab_w = width // len(TABS)
        top = 84
        bottom = d.ground_y - 30
        return {'x': x, 'w': width, 'tab_w': tab_w, 'tabs_y': 48,
                'view': pygame.Rect(x, top, width, max(60, bottom - top)),
                'tab_rects': [pygame.Rect(x + i * tab_w, 48, tab_w - 2, 28) for i in range(len(TABS))]}

    def body_scale(self, w):
        return 2 if w >= 520 else 1

    # ------------------------------------------------------------------------------------------
    # small drawing helpers
    # ------------------------------------------------------------------------------------------
    def box(self, surface, rect, fill=PU_SAND, edge=PU_DARK, radius=6):
        pygame.draw.rect(surface, edge, rect, border_radius=radius)
        pygame.draw.rect(surface, fill, rect.inflate(-4, -4), border_radius=max(1, radius - 1))

    def text(self, surface, text, pos, scale=1, anchor='topleft', fill=PU_WHITE, outline=PU_DARK, gradient=None, shadow=None):
        style = {'fill': fill}
        if outline:
            style['outline'] = outline
        if gradient:
            style['gradient'] = gradient
        if shadow:
            style['shadow'] = shadow
        img = self.g.font.render(text, scale, **style)
        rect = img.get_rect(**{anchor: pos})
        surface.blit(img, rect)
        return rect

    def fit(self, text, width, scale, **style):
        return self.g.fit_text(text, max(8, int(width)), scale, **style)

    def bar(self, surface, rect, frac, color=(255, 190, 64), label=None):
        pygame.draw.rect(surface, PU_DARK, rect, border_radius=rect.height // 2)
        inner = rect.inflate(-4, -4)
        pygame.draw.rect(surface, (120, 96, 110), inner, border_radius=max(1, inner.height // 2))
        w = int(inner.width * PU_clamp(frac, 0.0, 1.0))
        if w > 0:
            fill = pygame.Rect(inner.x, inner.y, max(w, min(inner.height, inner.width)), inner.height)
            pygame.draw.rect(surface, color, fill, border_radius=max(1, inner.height // 2))
            pygame.draw.rect(surface, mix(color, PU_WHITE, 0.45), (fill.x + 3, fill.y + 1, max(1, fill.width - 6), max(1, fill.height // 3)),
                             border_radius=1)
        if label:
            img = self.g.font.render(label, 1, fill=PU_WHITE, outline=PU_DARK)
            surface.blit(img, img.get_rect(center=rect.center))

    def button(self, ctx, rect, label, action, arg=None, active=False, scale=1):
        """A small rounded button on a page; records the hotspot."""
        pygame.draw.rect(ctx.s, PU_DARK, rect, border_radius=7)
        pygame.draw.rect(ctx.s, PU_ORANGE if active else (120, 96, 110), rect.inflate(-4, -4), border_radius=6)
        img = self.fit(label, rect.width - 8, scale, fill=PU_WHITE, outline=PU_DARK)
        ctx.s.blit(img, img.get_rect(center=rect.center))
        ctx.hot.append((pygame.Rect(rect), action, arg))

    def header(self, ctx, title, right=''):
        rect = pygame.Rect(0, ctx.y, ctx.w, 28)
        self.g.draw_header_bar(ctx.s, rect, title, right)
        ctx.y += 28 + 6

    def rows(self, ctx, rows, value_scale=2):
        """A card with label/value lines.  rows = [(label, value)] or [(label, value, color)]."""
        if not rows:
            return
        h = 8 + 24 * len(rows)
        rect = pygame.Rect(0, ctx.y, ctx.w, h)
        self.box(ctx.s, rect)
        for i, row in enumerate(rows):
            y = rect.y + 4 + i * 24
            if i % 2 == 1:
                pygame.draw.rect(ctx.s, STRIPE, (rect.x + 4, y, rect.w - 8, 24))
            label, value = row[0], str(row[1])
            color = row[2] if len(row) > 2 else PU_WHITE
            val = self.fit(value, ctx.w * 0.45, value_scale, fill=color, outline=PU_DARK)
            ctx.s.blit(val, val.get_rect(midright=(rect.right - 12, y + 12)))
            lab = self.fit(label, ctx.w - val.get_width() - 36, 1, fill=MAUVE, outline=None)
            ctx.s.blit(lab, lab.get_rect(midleft=(rect.x + 12, y + 12)))
        ctx.y += h + 10

    def note(self, ctx, text, color=MAUVE, scale=1):
        lines = self.wrap(text, ctx.w - 8, scale)
        for line in lines:
            img = self.g.font.render(line, scale, fill=color)
            ctx.s.blit(img, (4, ctx.y))
            ctx.y += 7 * scale + 5
        ctx.y += 4

    def wrap(self, text, width, scale):
        words, lines, cur = text.upper().split(), [], ''
        per = max(4, int(width // (6 * scale)))
        for word in words:
            trial = (cur + ' ' + word).strip()
            if len(trial) <= per:
                cur = trial
            else:
                if cur:
                    lines.append(cur)
                cur = word
        if cur:
            lines.append(cur)
        return lines or ['']

    def empty_state(self, ctx, message, h=70):
        rect = pygame.Rect(0, ctx.y, ctx.w, h)
        self.box(ctx.s, rect, fill=SAND_LOCK)
        lines = self.wrap(message, ctx.w - 30, 1)
        total = len(lines) * 14
        y = rect.centery - total // 2 + 3
        for line in lines:
            img = self.g.font.render(line, 1, fill=PU_WHITE, outline=PU_DARK)
            ctx.s.blit(img, img.get_rect(midtop=(rect.centerx, y)))
            y += 14
        ctx.y += h + 10

    # ------------------------------------------------------------------------------------------
    # avatar / badges
    # ------------------------------------------------------------------------------------------
    def avatar_index(self):
        g = self.g
        idx = self.p.data['avatar']
        if idx >= 0 and idx < len(g.assets.skins) and g.skin_ok(idx):
            return idx
        return g.skin_index

    def draw_avatar(self, surface, rect, level=None, scale=2):
        skin = self.g.assets.skins[self.avatar_index()]
        pygame.draw.rect(surface, PU_DARK, rect, border_radius=10)
        inner = rect.inflate(-6, -6)
        pygame.draw.rect(surface, (112, 192, 232), inner, border_radius=8)
        pygame.draw.rect(surface, (150, 220, 255), (inner.x, inner.y, inner.w, inner.h // 2), border_radius=8)
        pygame.draw.rect(surface, (118, 196, 66), (inner.x, inner.bottom - 10, inner.w, 10), border_bottom_left_radius=8,
                         border_bottom_right_radius=8)
        frame = skin.frames[1]
        sc = max(1, min(scale, (inner.w - 6) // frame.get_width()))
        img = pygame.transform.scale(frame, (frame.get_width() * sc, frame.get_height() * sc))
        surface.blit(img, img.get_rect(center=(inner.centerx, inner.centery - 2)))
        if level is not None:
            c = (rect.right - 4, rect.bottom - 4)
            r = 15 if rect.w >= 60 else 11
            pygame.draw.circle(surface, PU_DARK, c, r)
            pygame.draw.circle(surface, PU_ORANGE, c, r - 2)
            pygame.draw.circle(surface, mix(PU_ORANGE, PU_WHITE, 0.4), (c[0] - 2, c[1] - 3), max(2, r // 4))
            lab = self.fit(str(level), r * 2 - 6, 2 if r >= 14 else 1, fill=PU_WHITE, outline=PU_DARK)
            surface.blit(lab, lab.get_rect(center=c))

    def ach_info(self, key):
        return self.p.catalog.get('achievements', {}).get(key)

    # ------------------------------------------------------------------------------------------
    # PAGES (cached)
    # ------------------------------------------------------------------------------------------
    def signature(self):
        g = self.g
        wx = g.weather.tracker.count
        ev = sum(self.p.live['event_counts']().values())
        return (self.p.rev, len(g.save['unlocked']), wx, ev, len(g.save['secrets']), len(g.save['seen']),
                self.p.data['avatar'], g.skin_index)

    def _get_page(self, tab, w):
        key = (self.signature(), w, self.score_n, self.score_mode, self.hist_sort, self.hist_desc, self.hist_mode)
        cached = self.pages.get(tab)
        if cached is not None and cached[0] == key:
            return cached[1], cached[2]
        surf = pygame.Surface((w, PAGE_MAX_H), pygame.SRCALPHA)
        ctx = Ctx(surf, w)
        getattr(self, '_build_' + tab)(ctx)
        h = max(1, min(ctx.y, PAGE_MAX_H))
        page = surf.subsurface((0, 0, w, h)).copy()
        self.pages[tab] = (key, page, ctx.hot)
        return page, ctx.hot

    # -- OVERVIEW ------------------------------------------------------------------------------
    def _build_overview(self, ctx):
        g, p = self.g, self.p
        s = p.summary()
        t = s['totals']
        w = ctx.w
        card = pygame.Rect(0, 0, w, 124)
        self.box(ctx.s, card)
        self.draw_avatar(ctx.s, pygame.Rect(12, 12, 84, 84), level=s['level'])
        x = 112
        room = w - x - 84
        name = self.fit(s['name'], room, 3, fill=PU_WHITE, outline=PU_DARK, shadow=(60, 40, 52))
        ctx.s.blit(name, (x, 10))
        title = self.fit(s['title'], w - x - 12, 1, fill=(226, 92, 34), outline=None)
        ctx.s.blit(title, (x, 40))
        rank = s['rank']
        chip = self.g.font.render(rank, 1, fill=PU_DARK)
        chip_r = pygame.Rect(x, 54, chip.get_width() + 14, 16)
        pygame.draw.rect(ctx.s, PU_DARK, chip_r, border_radius=8)
        pygame.draw.rect(ctx.s, RANK_COLORS.get(rank, GOLD), chip_r.inflate(-3, -3), border_radius=7)
        ctx.s.blit(chip, chip.get_rect(center=chip_r.center))
        lv = self.g.font.render('LEVEL %d' % s['level'], 1, fill=PU_WHITE, outline=PU_DARK)
        ctx.s.blit(lv, lv.get_rect(midleft=(chip_r.right + 8, chip_r.centery)))
        bar = pygame.Rect(x, 76, w - x - 12, 18)
        self.bar(ctx.s, bar, s['frac'], color=(255, 190, 64), label='%s / %s XP' % (fmt_number(s['into']), fmt_number(s['need'])))
        left = s['need'] - s['into']
        nxt = self.g.font.render('%s XP TO LEVEL %d   TOTAL %s XP' % (fmt_number(left), s['level'] + 1, fmt_number(s['xp'])), 1, fill=MAUVE)
        ctx.s.blit(nxt, (x, 100))
        self.button(ctx, pygame.Rect(w - 12 - 62, 12, 62, 22), 'EDIT', 'edit')
        ctx.y = card.bottom + 10

        gap = 8
        cw = (w - gap) // 2
        ach = p.achievement_summary()
        disc = p.discovery_summary()
        found, total = sum(c['found'] for c in disc), sum(c['total'] for c in disc)
        since = fmt_date(s['created'])
        cards = [('PLAYTIME', fmt_playtime(t['playtime'])),
                 ('GAMES PLAYED', fmt_number(t['games'] + t['abandoned'])),
                 ('PIPES PASSED', fmt_number(t['pipes'])),
                 ('ACHIEVEMENTS', '%d/%d' % (ach['done'], ach['total'])),
                 ('DISCOVERIES', '%d/%d' % (found, total)),
                 ('PROFILE CREATED' if s['created_exact'] else 'TRACKING SINCE', since)]
        for i, (label, value) in enumerate(cards):
            r = pygame.Rect((i % 2) * (cw + gap), ctx.y + (i // 2) * 54, cw, 48)
            self.box(ctx.s, r)
            lab = self.fit(label, cw - 20, 1, fill=MAUVE, outline=None)
            ctx.s.blit(lab, (r.x + 10, r.y + 8))
            val = self.fit(value, cw - 20, 2, fill=PU_WHITE, outline=PU_DARK)
            ctx.s.blit(val, (r.x + 10, r.y + 22))
        ctx.y += 3 * 54

        modes = p.mode_list()
        r = pygame.Rect(0, ctx.y, w, 24 + 18 * max(1, len(modes)) + 6)
        self.box(ctx.s, r)
        lab = self.g.font.render('PERSONAL BEST', 1, fill=MAUVE)
        ctx.s.blit(lab, (r.x + 10, r.y + 8))
        for i, (mid, mname) in enumerate(modes):
            best = p.stats.mode(mid)['best']
            line_y = r.y + 24 + i * 18
            self.text(ctx.s, mname, (r.x + 10, line_y), 1, fill=PU_WHITE)
            self.text(ctx.s, str(best) if best else '-', (r.right - 12, line_y - 3), 2, 'topright', fill=PU_WHITE)
        ctx.y = r.bottom + 12

        self.header(ctx, 'FEATURED ACHIEVEMENTS', '%d/%d' % (len(p.featured()), FEATURED_MAX))
        feats = p.featured()
        slot_w = (w - 2 * gap) // FEATURED_MAX
        for i in range(FEATURED_MAX):
            r = pygame.Rect(i * (slot_w + gap), ctx.y, slot_w, 64)
            self.box(ctx.s, r, fill=PU_SAND if i < len(feats) else SAND_LOCK)
            if i < len(feats):
                a = self.ach_info(feats[i])
                medal = g.medal_images.get(a['tier']) if a else None
                if medal:
                    ctx.s.blit(medal, medal.get_rect(midtop=(r.centerx, r.y + 4)))
                nm = self.fit(a['name'] if a else feats[i], slot_w - 10, 1, fill=PU_WHITE, outline=PU_DARK)
                ctx.s.blit(nm, nm.get_rect(midbottom=(r.centerx, r.bottom - 6)))
            else:
                ctx.s.blit(g.locked_icon, g.locked_icon.get_rect(midtop=(r.centerx, r.y + 6)))
                em = self.g.font.render('EMPTY', 1, fill=PU_WHITE, outline=PU_DARK)
                ctx.s.blit(em, em.get_rect(midbottom=(r.centerx, r.bottom - 6)))
            ctx.hot.append((r, 'edit', None))
        ctx.y += 64 + 10
        if not feats:
            self.note(ctx, 'PICK UP TO THREE UNLOCKED ACHIEVEMENTS TO SHOW OFF. PRESS EDIT.')
        latest = ach['latest']
        if latest and self.ach_info(latest):
            info = self.ach_info(latest)
            ctx.y += 2
            self.rows(ctx, [('LATEST ACHIEVEMENT', info['name'])])
        ctx.y += 6

    # -- STATS ---------------------------------------------------------------------------------
    def _build_stats(self, ctx):
        g, p = self.g, self.p
        t = p.stats.totals()
        modes = p.mode_list()
        d = p.data
        pow_applicable = any('powerups' in p.mode_extras(m) for m, _ in modes)
        self.header(ctx, 'GENERAL', '')
        rows = [('GAMES PLAYED (STARTED)', t['started']), ('GAMES COMPLETED', t['games']),
                ('DEATHS', t['deaths']), ('TOTAL PLAYTIME', fmt_time(t['playtime'])),
                ('AVERAGE GAME DURATION', fmt_time(t['avg_duration']) if t['avg_duration'] is not None else '-'),
                ('BEST SURVIVAL TIME', fmt_time(t['best_secs']) if t['best_secs'] else '-'),
                ('LONGEST SESSION (FLYING)', fmt_time(d['longest_session']) if d['longest_session'] else '-'),
                ('TOTAL PIPES PASSED', t['pipes']),
                ('AVERAGE PIPES PER GAME', '%.1f' % t['avg_pipes'] if t['avg_pipes'] is not None else '-')]
        for mid, name in modes:
            m = p.stats.mode_summary(mid)
            rows.append(('HIGHEST SCORE (%s)' % name, m['best'] if m['best'] else '-'))
        for mid, name in modes:
            m = p.stats.mode_summary(mid)
            rows.append(('AVERAGE SCORE (%s)' % name, '%.1f' % m['avg_score'] if m['avg_score'] is not None else '-'))
        self.rows(ctx, rows)
        if d['legacy']:
            self.note(ctx, 'AVERAGES USE GAMES TRACKED SINCE THE PROFILE UPDATE. OLDER TOTALS COME FROM YOUR EARLIER SAVE.')
        self.header(ctx, 'GAMEPLAY', '')
        disc = p.discovery_summary()
        weather = [c for c in disc if c['id'] == 'weather']
        rows = []
        if pow_applicable:
            rows += [('POWER-UPS COLLECTED', t['powerups']), ('SHIELDS COLLECTED', t['shields_gained']),
                     ('SHIELDS CONSUMED', t['shields_consumed']),
                     ('MOST SHIELDS HELD AT ONCE', int(d['records'].get('max_shields', {}).get('value', 0)) or '-'),
                     ('RANDOM EVENTS ENCOUNTERED', t['events_seen']), ('RANDOM EVENTS SURVIVED', t['events_survived'])]
        if weather:
            rows.append(('WEATHER TYPES DISCOVERED', '%d/%d' % (weather[0]['found'], weather[0]['total'])))
        rows.append(('DISCOVERIES UNLOCKED', '%d/%d' % (sum(c['found'] for c in disc), sum(c['total'] for c in disc))))
        rows.append(('TOTAL XP EARNED', fmt_number(d['xp'])))
        self.rows(ctx, rows)
        deaths = p.analytics.death_reasons()
        if deaths:
            self.header(ctx, 'HOW RUNS ENDED', '')
            self.rows(ctx, [(DEATH_LABELS.get(k, k.replace('_', ' ').upper()), n) for k, n in deaths[:5]])
        self.header(ctx, 'PERSONAL RECORDS', '')
        recs = p.stats.record_rows(modes)
        if recs:
            self._records_card(ctx, recs)
        else:
            self.empty_state(ctx, 'NO RECORDS YET. FLY A FEW RUNS TO SET YOUR FIRST ONES.')
        self.header(ctx, 'SCORE PROGRESSION', '')
        self._score_chart(ctx, modes)
        self.header(ctx, 'GAMES PER DAY', 'LAST 14 DAYS')
        self._activity_chart(ctx)
        if pow_applicable:
            self.header(ctx, 'POWER-UP USAGE', '')
            self._powerup_chart(ctx)

    def _records_card(self, ctx, recs):
        h = 8 + 34 * len(recs)
        rect = pygame.Rect(0, ctx.y, ctx.w, h)
        self.box(ctx.s, rect)
        for i, (label, value, date, mode, _slot) in enumerate(recs):
            y = rect.y + 4 + i * 34
            if i % 2 == 1:
                pygame.draw.rect(ctx.s, STRIPE, (rect.x + 4, y, rect.w - 8, 34))
            val = self.fit(value, ctx.w * 0.3, 2, fill=PU_WHITE, outline=PU_DARK)
            ctx.s.blit(val, val.get_rect(midright=(rect.right - 12, y + 12)))
            lab = self.fit(label, ctx.w - val.get_width() - 36, 1, fill=MAUVE, outline=None)
            ctx.s.blit(lab, (rect.x + 12, y + 5))
            date_txt = ('ACHIEVED ' + date) if date != '-' else 'DATE UNKNOWN (BEFORE THE PROFILE)'
            ctx.s.blit(self.fit(date_txt, ctx.w - 30, 1, fill=GREEN_TXT, outline=None), (rect.x + 12, y + 19))
        ctx.y += h + 10

    def _chip_row(self, ctx, items, action, current, y=None):
        """A row of small toggle buttons; items = [(label, arg)]."""
        y = ctx.y if y is None else y
        bw = (ctx.w - 6 * (len(items) - 1)) // max(1, len(items))
        for i, (label, arg) in enumerate(items):
            self.button(ctx, pygame.Rect(i * (bw + 6), y, bw, 22), label, action, arg, active=(arg == current))
        return y + 22 + 8

    def _score_chart(self, ctx, modes):
        p = self.p
        if self.score_mode not in [m for m, _ in modes] and modes:
            self.score_mode = modes[0][0]
        ctx.y = self._chip_row(ctx, [('LAST %d' % n, n) for n in SCORE_RANGES], 'score_n', self.score_n)
        if len(modes) > 1:
            ctx.y = self._chip_row(ctx, [(name, mid) for mid, name in modes], 'score_mode', self.score_mode)
        values = p.analytics.score_series(self.score_n, self.score_mode)
        h = 150
        rect = pygame.Rect(0, ctx.y, ctx.w, h)
        if len(values) < 2:
            self.empty_state(ctx, 'PLAY MORE GAMES TO GENERATE YOUR STATISTICS. (%d OF 2 NEEDED)' % len(values), h=70)
            return
        self.box(ctx.s, rect)
        plot = pygame.Rect(rect.x + 40, rect.y + 16, rect.w - 54, h - 44)
        top = max(1, max(values))
        for frac in (0.0, 0.5, 1.0):
            gy = plot.bottom - int(plot.h * frac)
            pygame.draw.line(ctx.s, (196, 188, 124), (plot.x, gy), (plot.right, gy), 1)
            lab = self.g.font.render(str(int(round(top * frac))), 1, fill=MAUVE)
            ctx.s.blit(lab, lab.get_rect(midright=(plot.x - 5, gy)))
        avg = sum(values) / float(len(values))
        ay = plot.bottom - int(plot.h * avg / top)
        for x in range(plot.x, plot.right, 8):
            pygame.draw.line(ctx.s, (84, 160, 96), (x, ay), (x + 4, ay), 1)
        n = len(values)
        pts = [(plot.x + int(plot.w * (i / float(n - 1))), plot.bottom - int(plot.h * v / top)) for i, v in enumerate(values)]
        pygame.draw.lines(ctx.s, PU_DARK, False, pts, 4)
        pygame.draw.lines(ctx.s, (226, 92, 34), False, pts, 2)
        best_i = max(range(n), key=lambda i: values[i])
        for i, pt in enumerate(pts):
            pygame.draw.circle(ctx.s, PU_DARK, pt, 4 if n <= 30 else 3)
            pygame.draw.circle(ctx.s, GOLD if i == best_i else PU_WHITE, pt, 2)
        foot = self.g.font.render('OLDEST', 1, fill=MAUVE)
        ctx.s.blit(foot, (plot.x, plot.bottom + 8))
        foot = self.g.font.render('LATEST', 1, fill=MAUVE)
        ctx.s.blit(foot, foot.get_rect(topright=(plot.right, plot.bottom + 8)))
        info = self.g.font.render('AVG %.1f  BEST %d  (%d GAMES)' % (avg, values[best_i], n), 1, fill=GREEN_TXT)
        ctx.s.blit(info, info.get_rect(midtop=(plot.centerx, plot.bottom + 8)))
        ctx.y += h + 10

    def _activity_chart(self, ctx):
        data = self.p.analytics.daily_activity(14)
        total = sum(n for _, n in data)
        h = 120
        if total == 0:
            self.empty_state(ctx, 'NO GAMES IN THE LAST 14 DAYS. PLAY MORE GAMES TO GENERATE YOUR STATISTICS.')
            return
        rect = pygame.Rect(0, ctx.y, ctx.w, h)
        self.box(ctx.s, rect)
        plot = pygame.Rect(rect.x + 14, rect.y + 18, rect.w - 28, h - 44)
        top = max(1, max(n for _, n in data))
        slot = plot.w / float(len(data))
        bw = max(4, int(slot - 4))
        pygame.draw.line(ctx.s, PU_DARK, (plot.x, plot.bottom), (plot.right, plot.bottom), 2)
        for i, (label, n) in enumerate(data):
            x = plot.x + int(i * slot) + 2
            bh = int((plot.h - 4) * n / top)
            if n:
                r = pygame.Rect(x, plot.bottom - bh, bw, bh)
                pygame.draw.rect(ctx.s, PU_DARK, r.inflate(2, 2), border_radius=2)
                pygame.draw.rect(ctx.s, (255, 190, 64) if i == len(data) - 1 else (98, 190, 98), r, border_radius=2)
                if bw >= 12:
                    v = self.g.font.render(str(n), 1, fill=PU_DARK)
                    ctx.s.blit(v, v.get_rect(midbottom=(r.centerx, r.y - 2)))
            if i in (0, len(data) // 2, len(data) - 1):
                lab = self.g.font.render(label, 1, fill=MAUVE)
                ctx.s.blit(lab, lab.get_rect(midtop=(x + bw // 2 if i != len(data) - 1 else min(x + bw // 2, plot.right - 15), plot.bottom + 6)))
        ctx.y += h + 10

    def _hbar_chart(self, ctx, items, fmt, colors, empty_text):
        """items = [(label, value)]; one bar per row."""
        items = [i for i in items if i[1] > 0]
        if not items:
            self.empty_state(ctx, empty_text)
            return
        h = 12 + 26 * len(items)
        rect = pygame.Rect(0, ctx.y, ctx.w, h)
        self.box(ctx.s, rect)
        top = max(v for _, v in items)
        label_w = min(int(ctx.w * 0.34), max(len(l) for l, _ in items) * 6 + 8)
        for i, (label, value) in enumerate(items):
            y = rect.y + 8 + i * 26
            ctx.s.blit(self.fit(label, label_w, 1, fill=MAUVE, outline=None), (rect.x + 10, y + 7))
            track = pygame.Rect(rect.x + 14 + label_w, y + 2, ctx.w - label_w - 28, 20)
            self.bar(ctx.s, track, value / float(top), color=colors[i % len(colors)], label=fmt(value))
        ctx.y += h + 10

    def _powerup_chart(self, ctx):
        names = {k: v for k, v in self.p.catalog.get('powerups', {}).items()}
        rows = [(name, n) for _k, name, n in self.p.analytics.powerup_usage(names)]
        self._hbar_chart(ctx, rows, lambda v: str(v), ((86, 204, 255), (178, 128, 255), (255, 96, 140), (255, 214, 80)),
                         'COLLECT POWER-UPS IN POWER-UP MODE TO SEE WHICH YOU USE MOST.')

    # -- MODES ---------------------------------------------------------------------------------
    def _build_modes(self, ctx):
        p = self.p
        modes = p.mode_list()
        for mid, name in modes:
            m = p.stats.mode_summary(mid)
            extras = p.mode_extras(mid)
            self.header(ctx, name, '%d GAMES' % m['games'])
            rows = [('HIGHEST SCORE', m['best'] if m['best'] else '-'),
                    ('AVERAGE SCORE', '%.1f' % m['avg_score'] if m['avg_score'] is not None else '-'),
                    ('TOTAL PIPES PASSED', m['pipes']),
                    ('TOTAL PLAYTIME', fmt_time(m['playtime'])),
                    ('BEST SURVIVAL TIME', fmt_time(m['best_secs']) if m['best_secs'] else '-')]
            if 'powerups' in extras:
                rows.append(('POWER-UPS COLLECTED', m['powerups']))
            if 'shields' in extras:
                rows.append(('SHIELDS CONSUMED', m['shields_consumed']))
            if 'events' in extras:
                rows.append(('EVENTS ENCOUNTERED', m['events_seen']))
                rows.append(('EVENTS SURVIVED', m['events_survived']))
            self.rows(ctx, rows)
        if len(modes) > 1:
            self.header(ctx, 'MODE COMPARISON', '')
            self._comparison(ctx, modes)
        self.header(ctx, 'PLAYTIME BY MODE', '')
        data = p.analytics.playtime_by_mode(modes)
        self._hbar_chart(ctx, [(name, secs) for _m, name, secs in data], lambda v: fmt_playtime(v),
                         ((255, 190, 64), (178, 128, 255), (86, 204, 255)), 'PLAY MORE GAMES TO GENERATE YOUR STATISTICS.')
        self.note(ctx, 'CLASSIC SCORES COUNT PIPES, POWER-UP SCORES COUNT POINTS, SO SCORES ARE NOT COMPARED ACROSS MODES.')

    def _comparison(self, ctx, modes):
        p = self.p
        label_w = int(ctx.w * 0.34)
        col_w = (ctx.w - label_w - 12) // max(1, len(modes))
        sums = [p.stats.mode_summary(m) for m, _ in modes]
        lines = [('GAMES', [str(s['games']) for s in sums]),
                 ('HIGHEST', [str(s['best']) if s['best'] else '-' for s in sums]),
                 ('AVERAGE', ['%.1f' % s['avg_score'] if s['avg_score'] is not None else '-' for s in sums]),
                 ('PIPES', [fmt_number(s['pipes']) for s in sums]),
                 ('PLAYTIME', [fmt_playtime(s['playtime']) for s in sums])]
        h = 34 + 26 * len(lines)
        rect = pygame.Rect(0, ctx.y, ctx.w, h)
        self.box(ctx.s, rect)
        for j, (_mid, name) in enumerate(modes):
            cx = rect.x + 10 + label_w + j * col_w + col_w // 2
            ctx.s.blit(self.fit(name, col_w - 6, 1, fill=(226, 92, 34), outline=None), self.fit(name, col_w - 6, 1).get_rect(midtop=(cx, rect.y + 12)))
        for i, (label, vals) in enumerate(lines):
            y = rect.y + 30 + i * 26
            if i % 2 == 0:
                pygame.draw.rect(ctx.s, STRIPE, (rect.x + 4, y, rect.w - 8, 26))
            ctx.s.blit(self.fit(label, label_w, 1, fill=MAUVE, outline=None), (rect.x + 12, y + 9))
            for j, v in enumerate(vals):
                img = self.fit(v, col_w - 6, 2, fill=PU_WHITE, outline=PU_DARK)
                ctx.s.blit(img, img.get_rect(center=(rect.x + 10 + label_w + j * col_w + col_w // 2, y + 13)))
        ctx.y += h + 10

    # -- HISTORY (header cached; rows are drawn live from cached row surfaces) ---------------------------
    def _build_history(self, ctx):
        p = self.p
        modes = p.mode_list()
        n_all = len(p.history.runs)
        self.header(ctx, 'RUN HISTORY', '%d / %d' % (n_all, HISTORY_LIMIT))
        ctx.y = self._chip_row(ctx, [('SORT: DATE', 'date'), ('SORT: SCORE', 'score')], 'hist_sort', self.hist_sort)
        ctx.y = self._chip_row(ctx, [('NEWEST FIRST' if self.hist_desc else 'OLDEST FIRST', 'flip'),
                                     ('ALL', None)] + [(name, mid) for mid, name in modes], 'hist_mode',
                               self.hist_mode)
        # the 'flip' chip is not a mode: rewire its hotspot
        for i, (rect, action, arg) in enumerate(ctx.hot):
            if arg == 'flip':
                ctx.hot[i] = (rect, 'hist_flip', None)

    def history_runs(self):
        key = (self.p.rev, self.hist_sort, self.hist_desc, self.hist_mode)
        if self.list_cache is None or self.list_cache[0] != key:
            self.list_cache = (key, self.p.history.query(self.hist_mode, self.hist_sort, self.hist_desc))
        return self.list_cache[1]

    def history_header_height(self):
        return 28 + 6 + 30 + 30

    def row_surface(self, run, w):
        key = (run['id'], w, run['xp'], tuple(run['rec']))
        img = self.row_cache.get(key)
        if img is not None:
            return img
        if len(self.row_cache) > 160:
            self.row_cache.clear()
        mname = dict(self.p.mode_list()).get(run['mode'], run['mode'].upper())
        img = pygame.Surface((w, PU_ROW_H - 4), pygame.SRCALPHA)
        r = img.get_rect()
        self.box(img, r)
        self.text(img, '#%d' % run['id'], (10, 7), 1, fill=MAUVE, outline=None)
        sc = self.fit(str(run['score']), 90, 2, fill=PU_WHITE, outline=PU_DARK)
        img.blit(sc, (10, 20))
        chip = self.g.font.render(mname, 1, fill=PU_DARK)
        cr = pygame.Rect(0, 0, chip.get_width() + 12, 14)
        cr.midtop = (r.centerx - 10, 5)
        mcol = (255, 190, 64) if run['mode'] == 'classic' else (178, 128, 255)
        pygame.draw.rect(img, PU_DARK, cr, border_radius=7)
        pygame.draw.rect(img, mcol, cr.inflate(-3, -3), border_radius=6)
        img.blit(chip, chip.get_rect(center=cr.center))
        info = '%s  %dP  +%dXP' % (fmt_time(run['secs']), run['pipes'], run['xp'])
        img.blit(self.fit(info, w - 130, 1, fill=MAUVE, outline=None), (r.centerx - 62 if w > 300 else 80, 24))
        self.text(img, fmt_datetime(run['ts']), (w - 10, 7), 1, 'topright', fill=GREEN_TXT, outline=None)
        if run['rec']:
            tag = self.g.font.render('RECORD', 1, fill=PU_WHITE, outline=(200, 40, 40))
            img.blit(tag, tag.get_rect(bottomright=(w - 10, r.bottom - 6)))
        self.row_cache[key] = img
        return img

    # -- AWARDS --------------------------------------------------------------------------------
    def _build_awards(self, ctx):
        g, p = self.g, self.p
        a = p.achievement_summary()
        w = ctx.w
        card = pygame.Rect(0, ctx.y, w, 78)
        self.box(ctx.s, card)
        big = self.fit('%d / %d' % (a['done'], a['total']), 140, 4, fill=PU_WHITE, outline=PU_DARK, shadow=(60, 40, 52))
        ctx.s.blit(big, (14, card.y + 10))
        self.text(ctx.s, 'ACHIEVEMENTS UNLOCKED', (14, card.y + 56), 1, fill=MAUVE, outline=None)
        self.bar(ctx.s, pygame.Rect(card.x + 170 if w > 340 else card.x + 150, card.y + 24, w - (182 if w > 340 else 162), 24),
                 a['percent'] / 100.0, color=(255, 190, 64), label='%.1f%% COMPLETE' % a['percent'])
        ctx.y = card.bottom + 10
        self.header(ctx, 'PROGRESS BY MEDAL', '')
        tiers = [(t.upper(), a['by_tier'][t][0], a['by_tier'][t][1], t) for t in TIER_ORDER if t in a['by_tier']]
        h = 8 + 34 * len(tiers)
        rect = pygame.Rect(0, ctx.y, w, h)
        self.box(ctx.s, rect)
        for i, (label, done, total, tier) in enumerate(tiers):
            y = rect.y + 4 + i * 34
            medal = g.small_medals.get(tier)
            if medal:
                ctx.s.blit(medal, medal.get_rect(midleft=(rect.x + 12, y + 17)))
            ctx.s.blit(self.fit(label, 70, 1, fill=MAUVE, outline=None), (rect.x + 40, y + 13))
            track = pygame.Rect(rect.x + 112, y + 7, w - 124, 20)
            self.bar(ctx.s, track, (done / float(total)) if total else 0, color=TIER_COLORS.get(tier, GOLD),
                     label='%d/%d' % (done, total))
        ctx.y += h + 10
        self.header(ctx, 'HIGHLIGHTS', '')
        rows = []
        for title, key in (('RAREST UNLOCKED', a['rarest']), ('MOST RECENT', a['latest'])):
            info = self.ach_info(key) if key else None
            rows.append((title, info['name'] if info else '-'))
        rows.append(('XP FROM ACHIEVEMENTS', fmt_number(a['xp_ach'])))
        self.rows(ctx, rows)
        self.note(ctx, 'RAREST = HIGHEST MEDAL, SECRET ACHIEVEMENTS FIRST. MOST RECENT = LAST ONE UNLOCKED.')
        self.header(ctx, 'FEATURED', '%d/%d' % (len(p.featured()), FEATURED_MAX))
        feats = p.featured()
        if feats:
            self.rows(ctx, [('SLOT %d' % (i + 1), self.ach_info(k)['name']) for i, k in enumerate(feats) if self.ach_info(k)])
        else:
            self.empty_state(ctx, 'NO FEATURED ACHIEVEMENTS YET. CHOOSE THEM WITH EDIT.', h=56)
        bw = min(w, 300)
        self.button(ctx, pygame.Rect((w - bw) // 2, ctx.y, bw, 30), 'OPEN ALL ACHIEVEMENTS', 'open_ach', scale=2)
        ctx.y += 40
        self.button(ctx, pygame.Rect((w - bw) // 2, ctx.y, bw, 26), 'EDIT FEATURED', 'edit')
        ctx.y += 36

    # -- DISCOVER ------------------------------------------------------------------------------
    def _build_discover(self, ctx):
        p = self.p
        cats = p.discovery_summary()
        found, total = sum(c['found'] for c in cats), sum(c['total'] for c in cats)
        w = ctx.w
        card = pygame.Rect(0, ctx.y, w, 56)
        self.box(ctx.s, card)
        self.text(ctx.s, 'TOTAL DISCOVERIES', (12, card.y + 8), 1, fill=MAUVE, outline=None)
        self.bar(ctx.s, pygame.Rect(12, card.y + 24, w - 24, 22), found / float(total) if total else 0,
                 color=(98, 190, 98), label='%d / %d  (%.0f%%)' % (found, total, 100.0 * found / total if total else 0))
        ctx.y = card.bottom + 10
        rinfo = p.catalog.get('rarity_info', {})
        for c in cats:
            pct = 100.0 * c['found'] / c['total'] if c['total'] else 0
            self.header(ctx, c['label'], '%d/%d' % (c['found'], c['total']))
            self.bar(ctx.s, pygame.Rect(0, ctx.y, w, 18), c['found'] / float(c['total']) if c['total'] else 0,
                     color=(98, 190, 98), label='%.0f%%' % pct)
            ctx.y += 26
            if c['rarity'] and len(c['rarity']) > 1:
                order = [r for r in rinfo.get(c['id'], {}) if r in c['rarity']] or list(c['rarity'])
                chip_w = (w - 4 * (len(order) - 1)) // len(order)
                for i, rar in enumerate(order):
                    f_, t_ = c['rarity'][rar]
                    r = pygame.Rect(i * (chip_w + 4), ctx.y, chip_w, 30)
                    name, color = rinfo.get(c['id'], {}).get(rar, (rar.upper(), RARITY_COLORS.get(rar, GOLD)))
                    pygame.draw.rect(ctx.s, PU_DARK, r, border_radius=6)
                    pygame.draw.rect(ctx.s, mix(PU_DARK, color, 0.4), r.inflate(-4, -4), border_radius=5)
                    ctx.s.blit(self.fit(name, chip_w - 4, 1, fill=PU_WHITE, outline=PU_DARK), self.fit(name, chip_w - 4, 1).get_rect(midtop=(r.centerx, r.y + 4)))
                    cnt = self.g.font.render('%d/%d' % (f_, t_), 1, fill=HOT, outline=PU_DARK)
                    ctx.s.blit(cnt, cnt.get_rect(midbottom=(r.centerx, r.bottom - 4)))
                ctx.y += 38
            if c.get('items'):
                self._item_grid(ctx, c, rinfo.get(c['id'], {}))
            if c.get('note'):
                self.note(ctx, c['note'])
            ctx.y += 4

    def _item_grid(self, ctx, c, rinfo):
        w = ctx.w
        cols = 2 if w < 520 else 3
        gap = 6
        cw = (w - gap * (cols - 1)) // cols
        for i, (key, name, rarity, found) in enumerate(c['items']):
            r = pygame.Rect((i % cols) * (cw + gap), ctx.y + (i // cols) * 28, cw, 24)
            color = rinfo.get(rarity, ('', RARITY_COLORS.get(rarity, GOLD)))[1]
            pygame.draw.rect(ctx.s, PU_DARK, r, border_radius=6)
            pygame.draw.rect(ctx.s, PU_SAND if found else SAND_LOCK, r.inflate(-4, -4), border_radius=5)
            pygame.draw.circle(ctx.s, color if found else (120, 112, 100), (r.x + 12, r.centery), 4)
            lab = self.fit(name if found else '???', cw - 30, 1, fill=PU_WHITE if found else MAUVE, outline=PU_DARK if found else None)
            ctx.s.blit(lab, lab.get_rect(midleft=(r.x + 22, r.centery)))
        rows = (len(c['items']) + cols - 1) // cols
        ctx.y += rows * 28 + 4

    # ------------------------------------------------------------------------------------------
    # input
    # ------------------------------------------------------------------------------------------
    def view_height(self):
        return self.layout()['view'].height

    def max_scroll(self, tab_id=None):
        tab_id = tab_id or TABS[self.tab][0]
        lay = self.layout()
        if tab_id == 'history':
            n = len(self.history_runs())
            return max(0, n * PU_ROW_H - (lay['view'].height - self.history_header_height()))
        page, _ = self._get_page(tab_id, lay['w'])
        return max(0, page.get_height() - lay['view'].height)

    def scroll_by(self, dy):
        tab_id = TABS[self.tab][0]
        if self.edit or self.detail is not None:
            return
        if tab_id == 'history':
            self.hist_scroll = PU_clamp(self.hist_scroll + dy, 0, self.max_scroll('history'))
        else:
            self.scroll[tab_id] = PU_clamp(self.scroll[tab_id] + dy, 0, self.max_scroll(tab_id))

    def on_drag(self, pos):
        if self.drag:
            tab_id = TABS[self.tab][0]
            value = self.drag[1] - (pos[1] - self.drag[0])
            if tab_id == 'history':
                self.hist_scroll = PU_clamp(value, 0, self.max_scroll('history'))
            else:
                self.scroll[tab_id] = PU_clamp(value, 0, self.max_scroll(tab_id))

    def current_scroll(self):
        tab_id = TABS[self.tab][0]
        return self.hist_scroll if tab_id == 'history' else self.scroll[tab_id]

    def on_key(self, key, text=''):
        g = self.g
        if self.edit:
            self.edit_key(key, text)
            return
        tab_id = TABS[self.tab][0]
        if self.detail is not None:
            if key in (K_ESCAPE, K_BACKSPACE, K_RETURN, K_KP_ENTER):
                self.detail = None
                g.audio.play('swoosh')
            elif key in (K_UP, K_DOWN):
                runs = self.history_runs()
                self.hist_sel = int(PU_clamp(self.hist_sel + (-1 if key == K_UP else 1), 0, max(0, len(runs) - 1)))
                if runs:
                    self.detail = runs[self.hist_sel]['id']
            return
        if key in (K_ESCAPE, K_BACKSPACE, K_u):
            self.close()
        elif key in (K_RIGHT, K_TAB) and not (key == K_TAB and pygame.key.get_mods() & KMOD_SHIFT):
            self.set_tab(self.tab + 1)
        elif key == K_LEFT or (key == K_TAB):
            self.set_tab(self.tab - 1)
        elif K_1 <= key <= K_1 + len(TABS) - 1:
            self.set_tab(key - K_1)
        elif tab_id == 'history' and key in (K_UP, K_DOWN, K_RETURN, K_KP_ENTER, K_s, K_r, K_f):
            self.history_key(key)
        elif key == K_UP:
            self.scroll_by(-40)
        elif key == K_DOWN:
            self.scroll_by(40)
        elif key == K_PAGEUP:
            self.scroll_by(-self.view_height() + 40)
        elif key == K_PAGEDOWN:
            self.scroll_by(self.view_height() - 40)
        elif key == K_HOME:
            self.scroll_by(-10 ** 6)
        elif key == K_END:
            self.scroll_by(10 ** 6)
        elif key in (K_RETURN, K_KP_ENTER) and tab_id in ('overview', 'awards'):
            self.open_edit()
        elif key == K_s and tab_id == 'stats':
            self.score_n = SCORE_RANGES[(SCORE_RANGES.index(self.score_n) + 1) % len(SCORE_RANGES)]
            g.audio.play('swoosh')
        elif key == K_f and tab_id == 'stats':
            self.cycle_score_mode()

    def cycle_score_mode(self):
        ids = [m for m, _ in self.p.mode_list()]
        if ids:
            cur = ids.index(self.score_mode) if self.score_mode in ids else -1
            self.score_mode = ids[(cur + 1) % len(ids)]
            self.g.audio.play('swoosh')

    def history_key(self, key):
        g = self.g
        runs = self.history_runs()
        if key == K_UP:
            self.hist_sel = int(PU_clamp(self.hist_sel - 1, 0, max(0, len(runs) - 1)))
            self.reveal_history()
        elif key == K_DOWN:
            self.hist_sel = int(PU_clamp(self.hist_sel + 1, 0, max(0, len(runs) - 1)))
            self.reveal_history()
        elif key in (K_RETURN, K_KP_ENTER):
            if runs:
                self.detail = runs[int(PU_clamp(self.hist_sel, 0, len(runs) - 1))]['id']
                g.audio.play('swoosh')
        elif key == K_s:
            self.set_hist(sort='score' if self.hist_sort == 'date' else 'date')
        elif key == K_r:
            self.set_hist(flip=True)
        elif key == K_f:
            ids = [None] + [m for m, _ in self.p.mode_list()]
            cur = ids.index(self.hist_mode) if self.hist_mode in ids else 0
            self.set_hist(mode=ids[(cur + 1) % len(ids)], mode_set=True)

    def set_hist(self, sort=None, flip=False, mode=None, mode_set=False):
        if sort:
            self.hist_sort = sort
        if flip:
            self.hist_desc = not self.hist_desc
        if mode_set:
            self.hist_mode = mode
        self.hist_sel, self.hist_scroll = 0, 0.0
        self.g.audio.play('swoosh')

    def reveal_history(self):
        lay = self.layout()
        view_h = lay['view'].height - self.history_header_height()
        top = self.hist_sel * PU_ROW_H
        if top < self.hist_scroll:
            self.hist_scroll = top
        elif top + PU_ROW_H > self.hist_scroll + view_h:
            self.hist_scroll = top + PU_ROW_H - view_h
        self.hist_scroll = PU_clamp(self.hist_scroll, 0, self.max_scroll('history'))

    def on_click(self, pos):
        g = self.g
        lay = self.layout()
        if self.edit:
            self.edit_click(pos)
            return
        if self.detail is not None:
            self.detail = None
            g.audio.play('swoosh')
            return
        if g.icon_rects()[0].collidepoint(pos):
            self.close()
            return
        for i, rect in enumerate(lay['tab_rects']):
            if rect.collidepoint(pos):
                self.set_tab(i)
                return
        view = lay['view']
        if not view.collidepoint(pos):
            return
        tab_id = TABS[self.tab][0]
        scroll = int(self.current_scroll())
        if tab_id == 'history':
            page, hot = self._get_page('history', lay['w'])
            local = (pos[0] - view.x, pos[1] - view.y)
            for rect, action, arg in hot:
                if rect.collidepoint(local):
                    self.do_action(action, arg)
                    return
            list_top = view.y + self.history_header_height()
            if pos[1] >= list_top:
                idx = int((pos[1] - list_top + scroll) // PU_ROW_H)
                runs = self.history_runs()
                if 0 <= idx < len(runs):
                    self.hist_sel = idx
                    self.detail = runs[idx]['id']
                    g.audio.play('swoosh')
                    return
            self.drag = (pos[1], self.hist_scroll)
            return
        page, hot = self._get_page(tab_id, lay['w'])
        local = (pos[0] - view.x, pos[1] - view.y + scroll)
        for rect, action, arg in hot:
            if rect.collidepoint(local):
                self.do_action(action, arg)
                return
        self.drag = (pos[1], self.scroll[tab_id])

    def do_action(self, action, arg):
        g = self.g
        if action == 'edit':
            self.open_edit()
        elif action == 'score_n':
            self.score_n = arg
            g.audio.play('swoosh')
        elif action == 'score_mode':
            self.score_mode = arg
            g.audio.play('swoosh')
        elif action == 'hist_sort':
            self.set_hist(sort=arg)
        elif action == 'hist_flip':
            self.set_hist(flip=True)
        elif action == 'hist_mode':
            self.set_hist(mode=arg, mode_set=True)
        elif action == 'open_ach':
            g.ach_return = 'profile'
            g.open_achievements()

    # ------------------------------------------------------------------------------------------
    # edit panel
    # ------------------------------------------------------------------------------------------
    EDIT_ROWS = ('name', 'bird', 'title', 'badge0', 'badge1', 'badge2')

    def open_edit(self):
        self.edit = {'row': 0, 'typing': False, 'buf': self.p.data['name']}
        self.g.audio.play('swoosh')

    def close_edit(self):
        if self.edit and self.edit.get('typing'):
            self.commit_name()
        self.edit = None
        self.p.flush()
        self.g.audio.play('swoosh')

    def commit_name(self):
        self.p.set_name(self.edit['buf'])
        self.edit['buf'] = self.p.data['name']
        self.edit['typing'] = False

    def avatar_options(self):
        g = self.g
        return [-1] + [i for i in range(len(g.assets.skins)) if g.skin_ok(i)]

    def title_options(self):
        return ['auto'] + [tid for tid, _n in self.p.available_titles()]

    def badge_options(self):
        info = self.p.catalog.get('achievements', {})
        return [''] + [k for k in self.p.live['achievements_done']() if k in info]

    def cycle(self, row, step):
        p, g = self.p, self.g
        if row == 'bird':
            opts = self.avatar_options()
            cur = p.data['avatar'] if p.data['avatar'] in opts else -1
            p.set_avatar(opts[(opts.index(cur) + step) % len(opts)])
        elif row == 'title':
            opts = self.title_options()
            cur = p.data['title'] if p.data['title'] in opts else 'auto'
            p.set_title(opts[(opts.index(cur) + step) % len(opts)])
        elif row.startswith('badge'):
            slot = int(row[5:])
            opts = self.badge_options()
            cur_list = (p.data['featured'] + [''] * FEATURED_MAX)[slot]
            cur = cur_list if cur_list in opts else ''
            p.set_featured(slot, opts[(opts.index(cur) + step) % len(opts)])
        else:
            return
        g.audio.play('swoosh')

    def edit_key(self, key, text):
        e = self.edit
        row = self.EDIT_ROWS[e['row']]
        if e['typing']:
            if key in (K_RETURN, K_KP_ENTER):
                self.commit_name()
                self.g.audio.play('point')
            elif key == K_ESCAPE:
                e['typing'] = False
                e['buf'] = self.p.data['name']
            elif key == K_BACKSPACE:
                e['buf'] = e['buf'][:-1]
            elif text and len(e['buf']) < NAME_MAX:
                ch = text.upper()
                if ch in NAME_CHARS:
                    e['buf'] += ch
            return
        if key in (K_ESCAPE, K_BACKSPACE):
            self.close_edit()
        elif key == K_UP:
            e['row'] = (e['row'] - 1) % len(self.EDIT_ROWS)
        elif key == K_DOWN or key == K_TAB:
            e['row'] = (e['row'] + 1) % len(self.EDIT_ROWS)
        elif key == K_LEFT:
            self.cycle(row, -1)
        elif key == K_RIGHT:
            self.cycle(row, +1)
        elif key in (K_RETURN, K_KP_ENTER):
            if row == 'name':
                e['typing'] = True
                e['buf'] = ''
            else:
                self.cycle(row, +1)

    def edit_layout(self):
        d = self.g.disp
        w = min(d.width - 24, 420)
        h = 36 + 6 * 40 + 46
        rect = pygame.Rect((d.width - w) // 2, max(52, (d.ground_y - h) // 2), w, h)
        rows = [pygame.Rect(rect.x + 10, rect.y + 36 + i * 40, w - 20, 34) for i in range(len(self.EDIT_ROWS))]
        done = pygame.Rect(rect.centerx - 60, rect.bottom - 40, 120, 28)
        return rect, rows, done

    def edit_click(self, pos):
        rect, rows, done = self.edit_layout()
        if done.collidepoint(pos) or not rect.collidepoint(pos):
            self.close_edit()
            return
        for i, r in enumerate(rows):
            if r.collidepoint(pos):
                self.edit['row'] = i
                row = self.EDIT_ROWS[i]
                if self.edit['typing'] and row != 'name':
                    self.commit_name()
                if row == 'name':
                    if not self.edit['typing']:
                        self.edit['typing'] = True
                        self.edit['buf'] = ''
                elif pos[0] < r.x + 40:
                    self.cycle(row, -1)
                else:
                    self.cycle(row, +1)
                return

    # ------------------------------------------------------------------------------------------
    # frame update / draw
    # ------------------------------------------------------------------------------------------
    def update(self, dt):
        g = self.g
        self.t += dt
        if self.anim < 1.0:
            self.anim = min(1.0, self.anim + dt / 0.2)
        # level-up banner: waits for a calm moment (never in the middle of a run, never over an achievement toast)
        if self.banner is None:
            if (self.p.xp.pending and g.state in ('over', 'ready') and not g.paused and g.toast is None
                    and g.view in ('game', 'profile', 'achievements')):
                self.start_banner()
        else:
            self.banner['t'] += dt
            for part in self.banner_parts:
                part[0] += part[2] * dt
                part[1] += part[3] * dt
                part[3] += 260 * dt
                part[4] -= dt
            self.banner_parts = [q for q in self.banner_parts if q[4] > 0]
            if self.banner['t'] >= BANNER_TIME:
                self.banner = None
                self.p.flush()

    def start_banner(self):
        ups = self.p.xp.take_levelups()
        if not ups:
            return
        titles = []
        for u in ups:
            titles += u['titles']
        lvl_from, lvl_to = ups[0]['from'], ups[-1]['to']
        self.banner = {'t': 0.0, 'from': lvl_from, 'to': lvl_to, 'titles': titles,
                       'rank': LevelCurve.rank(lvl_to)}
        d = self.g.disp
        import random
        rng = random.Random(lvl_to)
        self.banner_parts = []
        cx = d.width / 2.0
        for _ in range(34):
            ang = rng.uniform(-math.pi, 0)
            sp = rng.uniform(80, 260)
            self.banner_parts.append([cx + rng.uniform(-60, 60), 40.0, math.cos(ang) * sp, math.sin(ang) * sp - 40,
                                      rng.uniform(0.6, 1.3), rng.choice(((255, 226, 92), (252, 121, 67), (255, 255, 255),
                                                                        (150, 222, 238)))])
        self.g.audio.play('lv_up')
        self.p.flush(durable=True)

    def draw_banner(self, surface):
        b = self.banner
        if b is None:
            return
        g, d = self.g, self.g.disp
        t = b['t']
        if t < 0.45:
            k = PU_ease_out_back(t / 0.45)
        elif t < BANNER_TIME - 0.45:
            k = 1.0
        else:
            k = 1.0 - PU_ease_out_cubic(PU_clamp((t - (BANNER_TIME - 0.45)) / 0.45, 0, 1))
        width = min(d.width - 16, 380)
        height = 66
        rect = pygame.Rect((d.width - width) // 2, int(PU_lerp(-height - 6, 8, k)), width, height)
        pulse = 0.5 + 0.5 * math.sin(t * 9)
        pygame.draw.rect(surface, mix((255, 190, 64), PU_WHITE, pulse * 0.6), rect.inflate(6, 6), border_radius=11)
        pygame.draw.rect(surface, PU_DARK, rect, border_radius=9)
        pygame.draw.rect(surface, (40, 30, 56), rect.inflate(-4, -4), border_radius=8)
        head = self.fit('LEVEL UP!', width - 160, 3, gradient=((255, 244, 160), (244, 150, 44)), outline=PU_DARK, shadow=(20, 10, 30))
        surface.blit(head, head.get_rect(midleft=(rect.x + 14, rect.y + 24)))
        pop = 1.0 + 0.35 * max(0.0, 1.0 - (t - 0.3) / 0.5) if t > 0.3 else 1.0
        old = g.font.render('%d' % b['from'], 3, fill=(190, 180, 200), outline=PU_DARK)
        new = g.font.render('%d' % b['to'], 3, fill=PU_WHITE, outline=PU_DARK)
        new = pygame.transform.scale(new, (max(1, int(new.get_width() * pop)), max(1, int(new.get_height() * pop))))
        arrow = g.font.render('>', 3, fill=(255, 190, 64), outline=PU_DARK)
        x = rect.right - 14
        surface.blit(new, new.get_rect(midright=(x, rect.y + 26)))
        x -= new.get_width() + 8
        surface.blit(arrow, arrow.get_rect(midright=(x, rect.y + 26)))
        x -= arrow.get_width() + 8
        surface.blit(old, old.get_rect(midright=(x, rect.y + 26)))
        line = ('NEW TITLE: ' + b['titles'][-1]) if b['titles'] else (b['rank'] + ' RANK')
        sub = self.fit(line, width - 24, 1, fill=RANK_COLORS.get(b['rank'], GOLD) if not b['titles'] else HOT, outline=PU_DARK)
        surface.blit(sub, sub.get_rect(midbottom=(rect.centerx, rect.bottom - 8)))
        for x, y, _vx, _vy, life, color in self.banner_parts:
            size = 4 if life > 0.4 else 2
            surface.fill(color, (int(x), int(y), size, size))

    def draw_run_summary(self, surface, anchor_y, alpha):
        """On the game-over screen: XP earned this run and the level bar (called by Game.draw_over)."""
        rec = self.p.xp.last_record
        if rec is None or alpha <= 0:
            return
        g, d = self.g, self.g.disp
        if anchor_y + 44 > d.ground_y + 20:
            return
        s = self.p.summary()
        width = min(d.width - 40, 300)
        rect = pygame.Rect((d.width - width) // 2, anchor_y, width, 38)
        panel = pygame.Surface(rect.size, pygame.SRCALPHA)
        pygame.draw.rect(panel, (0, 0, 0, 120), panel.get_rect(), border_radius=8)
        txt = g.font.render('+%d XP' % rec['xp'], 2, fill=GOLD, outline=PU_DARK)
        panel.blit(txt, (10, 5))
        lv = g.font.render('LV %d' % s['level'], 2, fill=PU_WHITE, outline=PU_DARK)
        panel.blit(lv, lv.get_rect(topright=(width - 10, 5)))
        track = pygame.Rect(10, 26, width - 20, 8)
        pygame.draw.rect(panel, PU_DARK, track, border_radius=4)
        fill = track.inflate(-2, -2)
        fill.width = max(0, int(fill.width * s['frac']))
        if fill.width:
            pygame.draw.rect(panel, (255, 190, 64), fill, border_radius=3)
        if rec['rec']:
            tag = g.font.render('NEW RECORD!', 1, fill=PU_WHITE, outline=(200, 40, 40))
            panel.blit(tag, tag.get_rect(midtop=(width // 2 + 6, 8)))
        panel.set_alpha(int(255 * PU_clamp(alpha, 0, 1)))
        surface.blit(panel, rect)

    # -- main profile drawing -------------------------------------------------------------------------
    def draw(self, surface):
        g, d = self.g, self.g.disp
        lay = self.layout()
        mouse = pygame.mouse.get_pos()
        surface.blit(g.overlay('dim', (0, 0, 0), 120), (0, 0))
        title = g.fit_text('PLAYER PROFILE', d.width - 96, 3, gradient=((255, 226, 92), (244, 128, 36)),
                           outline=PU_DARK, shadow=(60, 40, 52))
        surface.blit(title, title.get_rect(center=(d.width // 2, 26)))
        for i, rect in enumerate(lay['tab_rects']):
            active = i == self.tab
            hover = rect.collidepoint(mouse)
            pygame.draw.rect(surface, PU_DARK, rect, border_radius=7)
            pygame.draw.rect(surface, PU_ORANGE if active else ((150, 122, 136) if hover else HEADER), rect.inflate(-4, -4), border_radius=6)
            label = TABS[i][2] if rect.w >= 112 else TABS[i][1]
            img = self.fit(label, rect.w - 8, 2 if rect.w >= 90 else 1, fill=PU_WHITE, outline=PU_DARK)
            surface.blit(img, img.get_rect(center=rect.center))
        view = lay['view']
        tab_id = TABS[self.tab][0]
        surface.set_clip(view.inflate(0, 4))
        slide = int((1.0 - PU_ease_out_cubic(self.anim)) * 26) * (1 if self.tab >= self.prev_tab else -1)
        if tab_id == 'history':
            self.draw_history(surface, lay, slide, mouse)
        else:
            page, hot = self._get_page(tab_id, lay['w'])
            max_s = max(0, page.get_height() - view.height)
            self.scroll[tab_id] = PU_clamp(self.scroll[tab_id], 0, max_s)
            sc = int(self.scroll[tab_id])
            if self.anim < 1.0:
                page.set_alpha(int(255 * self.anim))
            surface.blit(page, (view.x + slide, view.y), pygame.Rect(0, sc, view.width, view.height))
            if self.anim < 1.0:
                page.set_alpha(255)
            for rect, action, arg in hot:                      # hover state of the buttons
                r = rect.move(view.x, view.y - sc)
                if view.collidepoint(mouse) and r.collidepoint(mouse) and not self.edit and self.detail is None:
                    pygame.draw.rect(surface, PU_WHITE, r, 2, border_radius=7)
            self.scrollbar(surface, view, sc, max_s, page.get_height())
        surface.set_clip(None)
        hint = 'LEFT RIGHT TABS  UP DOWN SCROLL  ESC BACK'
        if tab_id == 'history':
            hint = 'S SORT  R REVERSE  F FILTER  ENTER DETAILS  ESC BACK'
        elif tab_id == 'stats':
            hint = 'S RANGE  F MODE  TABS LEFT RIGHT  ESC BACK'
        elif tab_id in ('overview', 'awards'):
            hint = 'ENTER EDIT PROFILE  TABS LEFT RIGHT  ESC BACK'
        img = self.fit(hint, d.width - 16, 1, fill=HOT, outline=PU_DARK)
        surface.blit(img, img.get_rect(center=(d.width // 2, d.ground_y - 14)))
        if self.detail is not None:
            self.draw_detail(surface)
        if self.edit:
            self.draw_edit(surface)

    def scrollbar(self, surface, view, sc, max_s, total):
        if max_s <= 0:
            return
        track = pygame.Rect(view.right + 3, view.y, 4, view.height)
        if track.right > self.g.disp.width:
            track.x = self.g.disp.width - 5
        pygame.draw.rect(surface, PU_DARK, track, border_radius=2)
        thumb = max(24, int(view.height * view.height / float(total)))
        ty = view.y + int((view.height - thumb) * sc / float(max_s))
        pygame.draw.rect(surface, PU_SAND, (track.x, ty, 4, thumb), border_radius=2)

    def draw_history(self, surface, lay, slide, mouse):
        view = lay['view']
        page, hot = self._get_page('history', lay['w'])
        head_h = self.history_header_height()
        surface.blit(page, (view.x, view.y), pygame.Rect(0, 0, view.width, head_h))
        for rect, action, arg in hot:
            r = rect.move(view.x, view.y)
            if r.collidepoint(mouse) and not self.edit and self.detail is None:
                pygame.draw.rect(surface, PU_WHITE, r, 2, border_radius=7)
        runs = self.history_runs()
        list_rect = pygame.Rect(view.x, view.y + head_h, view.width, view.height - head_h)
        surface.set_clip(list_rect.inflate(0, 2))
        max_s = self.max_scroll('history')
        self.hist_scroll = PU_clamp(self.hist_scroll, 0, max_s)
        sc = int(self.hist_scroll)
        if not runs:
            empty = 'NO RUNS IN HISTORY YET. PLAY A GAME TO RECORD YOUR FIRST RUN.' if self.hist_mode is None else \
                'NO RUNS FOR THIS MODE YET.'
            r = pygame.Rect(view.x, list_rect.y + 4, view.width, 70)
            self.box(surface, r, fill=SAND_LOCK)
            for i, line in enumerate(self.wrap(empty, r.w - 30, 1)):
                img = self.g.font.render(line, 1, fill=PU_WHITE, outline=PU_DARK)
                surface.blit(img, img.get_rect(midtop=(r.centerx, r.y + 22 + i * 14)))
        first = sc // PU_ROW_H
        for i in range(first, min(len(runs), first + list_rect.height // PU_ROW_H + 2)):
            y = list_rect.y + i * PU_ROW_H - sc
            img = self.row_surface(runs[i], view.width)
            surface.blit(img, (view.x + slide, y))
            sel = i == self.hist_sel
            r = pygame.Rect(view.x, y, view.width, PU_ROW_H - 4)
            if sel:
                pygame.draw.rect(surface, PU_ORANGE, r, 2, border_radius=6)
            elif r.collidepoint(mouse) and list_rect.collidepoint(mouse) and not self.edit and self.detail is None:
                pygame.draw.rect(surface, PU_WHITE, r, 1, border_radius=6)
        surface.set_clip(None)
        self.scrollbar(surface, list_rect, sc, max_s, len(runs) * PU_ROW_H)

    def draw_detail(self, surface):
        g, d = self.g, self.g.disp
        run = self.p.history.find(self.detail)
        surface.blit(g.overlay('dim', (0, 0, 0), 150), (0, 0))
        if run is None:
            self.detail = None
            return
        modes = dict(self.p.mode_list())
        names = self.p.catalog.get('weather', {})
        recs = dict((r[0], r[1]) for r in RECORDS)
        rec_names = []
        for slot in run['rec']:
            base = slot.split(':')[0]
            rec_names.append(recs.get(base, slot.upper()))
        pk = self.p.catalog.get('powerups', {})
        kinds = ', '.join('%s %d' % (pk.get(k, k.upper()), n) for k, n in sorted(run['kinds'].items())) or '-'
        rows = [('RUN', '#%d' % run['id']), ('DATE', fmt_datetime(run['ts'])),
                ('MODE', modes.get(run['mode'], run['mode'].upper())), ('SCORE', run['score']),
                ('PIPES PASSED', run['pipes']), ('SURVIVAL TIME', fmt_time(run['secs'])),
                ('XP EARNED', '+%d' % run['xp']), ('HOW IT ENDED', DEATH_LABELS.get(run['reason'], run['reason'].upper() or '-')),
                ('BEST COMBO', run['combo']), ('PERFECT PASSES', run['perfects'])]
        if 'powerups' in self.p.mode_extras(run['mode']):
            rows += [('POWER-UPS', run['powerups']), ('POWER-UP TYPES', kinds), ('SHIELDS USED', run['shields']),
                     ('EVENTS (MET / SURVIVED)', '%d / %d' % (run['events'], run['survived']))]
        weather = ', '.join(names.get(w, {}).get('name', w.upper()) for w in run['weather']) or '-'
        rows.append(('WEATHER', weather))
        rows.append(('NEW RECORDS', ', '.join(rec_names) if rec_names else 'NONE'))
        w = min(d.width - 20, 440)
        row_h = 24
        h = 44 + row_h * len(rows) + 28
        rect = pygame.Rect((d.width - w) // 2, max(8, (d.ground_y - h) // 2), w, min(h, d.ground_y - 16))
        self.box(surface, rect)
        title = g.fit_text('RUN DETAILS', w - 20, 2, gradient=((255, 226, 92), (244, 128, 36)), outline=PU_DARK)
        surface.blit(title, title.get_rect(midtop=(rect.centerx, rect.y + 10)))
        y = rect.y + 38
        surface.set_clip(rect.inflate(-8, -8))
        for i, (label, value) in enumerate(rows):
            if i % 2 == 1:
                pygame.draw.rect(surface, STRIPE, (rect.x + 6, y, w - 12, row_h))
            val = self.fit(str(value), w * 0.55, 1, fill=PU_WHITE, outline=PU_DARK)
            surface.blit(val, val.get_rect(midright=(rect.right - 14, y + row_h // 2)))
            surface.blit(self.fit(label, w * 0.4, 1, fill=MAUVE, outline=None), (rect.x + 14, y + 9))
            y += row_h
        surface.set_clip(None)
        hint = g.font.render('CLICK OR ESC TO CLOSE - UP DOWN OTHER RUNS', 1, fill=HOT, outline=PU_DARK)
        surface.blit(hint, hint.get_rect(midbottom=(rect.centerx, rect.bottom - 6)))

    def draw_edit(self, surface):
        g = self.g
        e = self.edit
        rect, rows, done = self.edit_layout()
        surface.blit(g.overlay('dim', (0, 0, 0), 170), (0, 0))
        self.box(surface, rect)
        title = g.fit_text('EDIT PROFILE', rect.w - 20, 2, gradient=((255, 226, 92), (244, 128, 36)), outline=PU_DARK)
        surface.blit(title, title.get_rect(midtop=(rect.centerx, rect.y + 10)))
        mouse = pygame.mouse.get_pos()
        p = self.p
        feats = (p.data['featured'] + [''] * FEATURED_MAX)[:FEATURED_MAX]
        for i, r in enumerate(rows):
            row = self.EDIT_ROWS[i]
            sel = i == e['row']
            pygame.draw.rect(surface, PU_ORANGE if sel else PU_DARK, r, border_radius=7)
            pygame.draw.rect(surface, SAND_LOCK if not sel else (240, 232, 170), r.inflate(-4, -4), border_radius=6)
            label = {'name': 'NAME', 'bird': 'BIRD', 'title': 'TITLE'}.get(row, 'BADGE ' + row[5:].replace('0', '1').replace('1', '1') if False else None)
            if label is None:
                label = 'BADGE %d' % (int(row[5:]) + 1)
            surface.blit(g.font.render(label, 1, fill=MAUVE), (r.x + 10, r.y + 6))
            cx0 = r.x + 62
            room = r.right - cx0 - 10
            if row == 'name':
                shown = e['buf'] + ('_' if e['typing'] and int(self.t * 2.5) % 2 == 0 else '')
                img = self.fit(shown or ' ', room, 2, fill=PU_WHITE, outline=PU_DARK)
                surface.blit(img, img.get_rect(midleft=(cx0, r.centery + 2)))
                if not e['typing']:
                    hint = g.font.render('ENTER TO TYPE', 1, fill=MAUVE)
                    surface.blit(hint, hint.get_rect(midright=(r.right - 8, r.bottom - 8)))
            else:
                if row == 'bird':
                    idx = p.data['avatar']
                    opts = self.avatar_options()
                    idx = idx if idx in opts else -1
                    text = 'ACTIVE BIRD' if idx == -1 else g.assets.skins[idx].name.upper()
                    skin = g.assets.skins[idx if idx >= 0 else g.skin_index]
                    spr = skin.frames[1]
                    surface.blit(spr, spr.get_rect(midright=(r.right - 30, r.centery + 2)))
                elif row == 'title':
                    opts = self.title_options()
                    cur = p.data['title'] if p.data['title'] in opts else 'auto'
                    text = 'AUTO (%s)' % p.current_title() if cur == 'auto' else dict(p.available_titles()).get(cur, '-')
                else:
                    key = feats[int(row[5:])]
                    info = self.ach_info(key) if key in p.live['achievements_done']() else None
                    text = info['name'] if info else 'EMPTY'
                    if info:
                        medal = g.small_medals.get(info['tier'])
                        if medal:
                            surface.blit(medal, medal.get_rect(midright=(r.right - 28, r.centery + 2)))
                img = self.fit(text, room - 62, 1 if row != 'name' else 2, fill=PU_WHITE, outline=PU_DARK)
                surface.blit(img, img.get_rect(midleft=(cx0 + 18, r.centery + 3)))
                for sign, ax in ((-1, r.x + 62), (1, r.right - 14)):
                    surface.blit(g.font.render('<' if sign < 0 else '>', 2, fill=PU_ORANGE if sel else MAUVE, outline=PU_DARK),
                                 (ax - (0 if sign < 0 else 4), r.centery - 9))
        hover = done.collidepoint(mouse)
        pygame.draw.rect(surface, PU_DARK, done, border_radius=7)
        pygame.draw.rect(surface, PU_ORANGE if hover else HEADER, done.inflate(-4, -4), border_radius=6)
        img = g.font.render('DONE', 2, fill=PU_WHITE, outline=PU_DARK)
        surface.blit(img, img.get_rect(center=done.center))
        hint = g.font.render('UP DOWN ROW  LEFT RIGHT CHANGE  ENTER TYPE NAME  ESC DONE', 1, fill=HOT, outline=PU_DARK)
        if hint.get_width() > rect.w:
            hint = g.fit_text('UP DOWN LEFT RIGHT ENTER ESC', rect.w - 8, 1, fill=HOT, outline=PU_DARK)
        surface.blit(hint, hint.get_rect(midtop=(rect.centerx, rect.bottom + 6)))

    # ------------------------------------------------------------------------------------------
    # main-menu pieces
    # ------------------------------------------------------------------------------------------
    def chip_rect(self):
        d = self.g.disp
        width = 14 * 12 + 112
        return pygame.Rect((d.width - width) // 2, d.ground_y - 68, width, 24)

    def draw_chip(self, surface, rect, hover):
        g = self.g
        accent = (255, 190, 64)
        pygame.draw.rect(surface, PU_DARK, rect, border_radius=12)
        pygame.draw.rect(surface, mix((30, 22, 46), accent, 0.4 if hover else 0.2), rect.inflate(-4, -4), border_radius=10)
        skin = g.assets.skins[self.avatar_index()]
        spr = skin.frames[1]
        small = pygame.transform.scale(spr, (20, max(1, int(20 * spr.get_height() / spr.get_width()))))
        surface.blit(small, small.get_rect(midleft=(rect.x + 8, rect.centery)))
        text = g.font.render('PLAYER PROFILE', 2, fill=PU_WHITE, outline=PU_DARK)
        surface.blit(text, text.get_rect(midleft=(rect.x + 32, rect.centery)))
        lvl = g.font.render('LV%d' % self.p.data['level'], 1, fill=PU_DARK)
        pill = pygame.Rect(0, 0, lvl.get_width() + 10, 14)
        key = g.font.render('U', 1, fill=PU_DARK)
        cap = key.get_rect(midright=(rect.right - 10, rect.centery)).inflate(8, 6)
        pill.midright = (cap.left - 6, rect.centery)
        pygame.draw.rect(surface, accent, pill, border_radius=7)
        surface.blit(lvl, lvl.get_rect(center=pill.center))
        pygame.draw.rect(surface, accent, cap, border_radius=4)
        surface.blit(key, key.get_rect(center=cap.center))

    def draw_icon_glyph(self, glyph, color):
        """The 28x28 menu icon: the profile bird with its level."""
        g = self.g
        spr = g.assets.skins[self.avatar_index()].frames[1]
        small = pygame.transform.scale(spr, (22, max(1, int(22 * spr.get_height() / spr.get_width()))))
        glyph.blit(small, small.get_rect(center=(13, 11)))
        lv = g.font.render(str(self.p.data['level']), 1, fill=color if color != PU_WHITE else GOLD, outline=PU_DARK)
        glyph.blit(lv, lv.get_rect(midbottom=(14, 28)))


# ---------------------------------------------------------------------------
# Player Profile adapters (v2.3.0). profile_system.py knows nothing about this file's classes: the Game
# hands it a catalog of the REAL registered content (so "12/15 weather" is always the truth of this
# build), a few live callables and the old save's counters (credited once, see PlayerProfile).
# ---------------------------------------------------------------------------
def build_profile_catalog(game):
    modes = [(m.id, m.name, tuple(getattr(m, 'profile_extras', ()))) for m in game.modes.ordered()]
    return {
        'achievements': {a.key: {'name': a.name, 'tier': a.tier, 'secret': a.secret, 'group': a.group}
                         for a in ACHIEVEMENTS},
        'weather': {w: {'name': d['name'], 'rarity': d['rarity']} for w, d in WEATHER.items()},
        'events': {e: {'name': d['name'], 'rarity': d['rarity']} for e, d in SURGE_EVENTS.items()},
        'phenomena': list(PHENOMENA),
        'pages': list(PAGES),
        'hidden_birds': list(HIDDEN_SKINS),
        'modes': modes,
        'powerups': {k: k.upper() for k in POWERUP_KINDS},
        'rarity_info': {
            'weather': {r: (i['name'], i['color']) for r, i in WEATHER_RARITY.items()},
            'events': {r: (i['name'], i['color']) for r, i in SURGE_RARITY.items()},
        },
    }


def build_profile_live(game):
    return {
        'achievements_done': lambda: list(game.achievements.done),
        'weather_found': lambda: list(game.weather.tracker.data['discovered']),
        'event_counts': lambda: dict(game.save.data['modes']['powerup'].get('events', {})),
        'phenomena_seen': lambda: list(game.save['seen']),
        'hidden_found': lambda: list(game.save['secrets']),
    }


def build_profile_legacy(save):
    """What a pre-profile save proves (read once, before the profile exists)."""
    data = save.data
    stats = data.get('stats') if isinstance(data.get('stats'), dict) else {}
    pu = data.get('modes', {}).get('powerup') if isinstance(data.get('modes'), dict) else None
    pu = clean_powerup_data(pu)
    pstats = pu.get('stats') if isinstance(pu.get('stats'), dict) else {}
    num = lambda v: v if isinstance(v, (int, float)) and not isinstance(v, bool) else 0
    classic_games = max(num(stats.get('losses')), num(stats.get('history_runs')))
    return {
        'modes': {
            'classic': {'best': num(data.get('best')), 'games': classic_games,
                        'pipes': num(data.get('pipes_total')), 'playtime': num(stats.get('play_seconds')),
                        'best_combo': num(stats.get('best_combo'))},
            'powerup': {'best': pu['best'], 'games': pu['games'], 'pipes': pu['pipes'],
                        'playtime': num(pstats.get('play_seconds')), 'best_secs': pu['longest'],
                        'powerups': pu['collected'], 'shields_consumed': pu['saved'],
                        'events_seen': sum(pu['events'].values()), 'best_combo': num(pstats.get('best_combo'))},
        },
        'powerups_by_kind': dict(pu['used']),
    }


def feed_profile(profile, event, data):
    """The one place where gameplay events reach the profile (called first thing in Game.emit)."""
    if event == 'score':
        profile.on_pipe_passed()
    elif event == 'pu_collect':
        profile.on_powerup_collected()
    elif event == 'pu_use':
        profile.on_powerup_used(data.get('kind'))
    elif event == 'pu_shields':
        profile.on_shields_changed(data.get('count', 0))
    elif event == 'pu_block':
        profile.on_shield_consumed()
    elif event == 'pu_event':
        profile.on_random_event_started(data.get('id'), bool(data.get('first')))
    elif event == 'pu_event_done':
        profile.on_random_event_survived(data.get('id'))
    elif event == 'weather_discovered':
        profile.on_weather_changed(data.get('weather'), bool(data.get('first')))
    elif event == 'secret_page':
        profile.on_secret_page(data.get('page'))
    elif event == 'phenomenon':
        profile.on_phenomenon(data.get('kind'))
    elif event == 'skin_unlock':
        profile.on_hidden_bird(data.get('which'))
    elif event == 'pu_easter':
        profile.on_star_found()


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
        self.audio_settings = AudioSettings(self.save, self.audio)
        self.font = PixelFont()
        self.backdrop = Backdrop(self.assets)
        self.pipe_art = PipeArt(self.assets)
        self.particles = Particles()
        self.combo = ComboSystem(self)
        self.ghost = GhostSystem(self)
        self.clock = pygame.time.Clock()
        self.weather = WeatherSystem(self)
        self.wcol = WeatherCollection(self)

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
        self.set_scroll = 0.0
        self.hist_entries = []                      # the history of the selected mode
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
        self.modes = ModeManager(self)
        self.mode = self.modes.selected()
        self.stats = self.mode.stats_dict()         # lifetime counters of the selected mode (Classic: the original ones)
        self.mode_screen = ModeScreen(self)
        self.ach_return = 'game'                    # where the achievements screen returns to ('profile' when opened from there)
        self.profile = PlayerProfile(self.save, build_profile_catalog(self), build_profile_live(self),
                                                    legacy=build_profile_legacy(self.save))
        self.profile_ui = ProfileScreen(self)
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
        self.profile.on_quit(self.run_secs, self.score)
        self.profile.flush(durable=True)
        self.save.set(durable=True)                 # keep the lifetime counters
        pygame.quit()
        sys.exit()

    def emit(self, event, **data):
        """Tell the achievement system something happened (see ACHIEVEMENTS)."""
        profile = getattr(self, 'profile', None)
        if profile is not None:
            feed_profile(profile, event, data)      # the profile sees every event, in every mode
        mode = getattr(self, 'mode', None)
        if mode is not None and mode.id != MODE_DEFAULT and event in CLASSIC_RUN_EVENTS:
            return                                  # Classic achievements are earned in Classic
        self.achievements.emit(event, self, **data)

    @property
    def best(self):
        return self.mode.best()

    def run_score(self):
        """The headline score of the current run (Classic: pipes passed)."""
        return self.mode.run_score()

    def set_mode(self, mode_id):
        """Select a mode (start screen only) and remember the choice."""
        mode = self.modes.modes.get(mode_id)
        if mode is None or self.state != 'ready':
            return
        if mode is not self.mode:
            self.mode.leave()
            self.mode = mode
            self.stats = mode.stats_dict()
            mode.enter()
            self.reset_round()
        self.save.data['modes']['selected'] = mode.id
        self.save.set()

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
        self.mode.reset_round()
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
            self.night_mix = 1.0 if (self.night_target or self.weather.wants_night) else 0.0
        self.bird = Bird(self.assets.skins[self.skin_index], self.bird_x(), self.ready_bird_y())
        self.mode.round_ready()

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
        self.profile.on_game_started(self.mode.id, self.weather.current)
        self.emit('run_start', waited=self.menu_time, hour=hour, periods=len(periods),
                  session_runs=self.session_runs)
        first_x = self.bird.x + FIRST_PIPE_LEAD
        self.pipes = [self.make_pair(first_x, None)]
        self.feed_pipes()
        self.ghost.begin_run()                      # before the first flap: the recording starts at rest
        self.mode.begin_run()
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
        plan = self.mode.pair_plan(previous)         # Classic: None, the original rules below
        if plan is None:
            gap = self.current_gap()
            top = self.pick_gap_top(previous.base_top if previous else None, gap)
        else:
            gap, top = plan['gap'], plan['top']
        amplitude = 0.0
        if self.score >= MOVING_PIPES_FROM and random.random() < min(0.5, (self.score - 10) * 0.04):
            room = min(top - GAP_TOP_ABS_MIN, self.disp.ground_y - gap - GAP_BOTTOM_MARGIN - top)
            amplitude = clamp(room, 0, MOVING_PIPE_AMPLITUDE)
        color = 'red' if self.night_target else 'green'
        return PipePair(x, top, gap, color, amplitude)

    def feed_pipes(self):
        last = self.pipes[-1]
        while True:
            plan = self.mode.pair_plan(last)
            spacing = plan['spacing'] if plan and plan['spacing'] else PIPE_SPACING * self.speed_factor()
            if last.x + spacing > self.disp.width + 40:
                break
            previous = last
            last = self.make_pair(last.x + spacing, last)
            self.pipes.append(last)
            self.mode.on_pair(previous, last)

    # -- window handling --------------------------------------------------------
    def on_display_changed(self, old_w, old_h):
        d = self.disp
        self.backdrop.resize(d.width, d.height)
        self.pipe_art.ensure(d.height)
        self.weather.resize(d.width, d.height, d.ground_y)
        if self.state == 'ready' or self.bird is None:
            return
        dh = d.height - old_h
        self.bird.y = max(0.0, self.bird.y + dh)
        self.bird.x = self.bird_x()
        self.particles.shift(dh)
        self.combo.shift(dh)
        self.ghost.shift(dh)
        self.mode.shift(dh)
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
            elif event.type == MOUSEBUTTONDOWN and self.view in ('achievements', 'history', 'settings', 'weather', 'profile') \
                    and event.button in (4, 5):                                          # mouse wheel
                step = -ACH_STEP if event.button == 4 else ACH_STEP
                if self.view == 'profile':
                    self.profile_ui.scroll_by(step)
                elif self.view == 'history':
                    self.scroll_history(step)
                elif self.view == 'settings':
                    self.scroll_settings(step)
                elif self.view == 'weather':
                    self.wcol.scroll_by(step)
                else:
                    self.scroll_achievements(step)
            elif event.type == MOUSEMOTION and self.mouse_down:
                if self.ach_drag:
                    self.ach_scroll = self.ach_drag[1] - (event.pos[1] - self.ach_drag[0])
                if self.hist_drag:
                    self.hist_scroll = self.hist_drag[1] - (event.pos[1] - self.hist_drag[0])
                if self.wcol.drag:
                    self.wcol.on_drag(event.pos)
                if self.profile_ui.drag:
                    self.profile_ui.on_drag(event.pos)
                x, y = event.pos
                if not (0 <= x < self.disp.width and 0 <= y < self.disp.height):
                    self.emit('window_leave')               # dragged out of the window
            elif event.type == MOUSEBUTTONUP and event.button == 1:
                self.mouse_down = False
                self.ach_drag = None
                self.hist_drag = None
                self.wcol.drag = None
                self.profile_ui.drag = None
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
        elif self.view == 'profile' and self.profile_ui.typing:
            self.profile_ui.on_key(key, text)        # typing a name: M, A, S... are letters here
        elif key == K_m:
            self.toggle_mute()
        elif self.view == 'profile':
            self.profile_ui.on_key(key, text)
        elif self.view == 'achievements':
            self.on_key_achievements(key)
        elif self.view == 'history':
            self.on_key_history(key)
        elif self.view == 'settings':
            self.on_key_settings(key)
        elif self.view == 'weather':
            self.wcol.on_key(key)
        elif self.view == 'modes':
            self.mode_screen.on_key(key)
        elif self.state == 'ready' and self.view == 'game' and self.menu_key(key):
            pass
        elif self.state == 'play' and not self.paused and self.resume_cd <= 0 and self.mode.on_key(key):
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
        elif self.state == 'ready' and key == K_t:
            self.wcol.open()
        elif self.state == 'ready' and key == K_u:
            self.profile_ui.open()
        elif self.state == 'ready' and key == K_g:
            self.mode_screen.open()
        elif self.state == 'ready' and key in (K_c, K_RIGHT):
            self.change_skin(+1)
        elif self.state == 'ready' and key == K_LEFT:
            self.change_skin(-1)

    def on_click(self, pos):
        pause_rect, mute_rect = self.icon_rects()
        if mute_rect.collidepoint(pos):
            self.toggle_mute()
        elif self.view == 'profile':
            self.profile_ui.on_click(pos)
        elif self.view == 'achievements':
            self.click_achievements(pos)
        elif self.view == 'history':
            self.click_history(pos)
        elif self.view == 'settings':
            self.click_settings(pos)
        elif self.view == 'weather':
            self.wcol.on_click(pos)
        elif self.view == 'modes':
            self.mode_screen.on_click(pos)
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
        elif self.state == 'ready' and self.weather_rect().collidepoint(pos):    # the cloud icon
            self.wcol.open()
        elif self.state == 'ready' and (self.profile_rect().collidepoint(pos)
                                        or self.profile_ui.chip_rect().collidepoint(pos)):   # profile icon / chip
            self.profile_ui.open()
        elif self.state == 'ready' and self.mode_chip_rect().collidepoint(pos):
            self.mode_screen.open()
        elif self.state == 'ready' and self.menu_zone(pos):
            self.on_menu_click(self.menu_zone(pos))
        elif self.state == 'play' and pause_rect.collidepoint(pos):
            self.toggle_pause()
        elif self.state == 'play' and not self.paused and self.resume_cd <= 0 and self.mode.on_click(pos):
            pass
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

    def mode_chip_rect(self):
        d = self.disp
        width = len('%s MODE' % self.mode.name) * 12 + 74
        return pygame.Rect((d.width - width) // 2, d.ground_y - 98, width, 26)      # below the banner, above the key hints

    def draw_mode_chip(self, surface):
        f, rect, accent = self.font, self.mode_chip_rect(), self.mode.accent
        hover = rect.collidepoint(pygame.mouse.get_pos())
        pygame.draw.rect(surface, DARK, rect, border_radius=13)
        pygame.draw.rect(surface, mix_color((30, 22, 46), accent, 0.4 if hover else 0.2), rect.inflate(-4, -4), border_radius=11)
        pygame.draw.circle(surface, accent, (rect.x + 15, rect.centery), 5)
        text = f.render('%s MODE' % self.mode.name, 2, WHITE, outline=DARK)
        surface.blit(text, text.get_rect(midleft=(rect.x + 28, rect.centery)))
        key = f.render('G', 1, DARK)
        cap = key.get_rect(midright=(rect.right - 10, rect.centery)).inflate(8, 6)
        pygame.draw.rect(surface, accent, cap, border_radius=4)
        surface.blit(key, key.get_rect(center=cap.center))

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
        back, self.ach_return = self.ach_return, 'game'
        self.view = 'profile' if back == 'profile' else 'game'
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
        profile = getattr(self, 'profile', None)
        if profile is not None:
            profile.on_achievement_unlocked(achievement.key)     # XP, once per achievement
        if self.state in ('dying', 'over') and self.last_run is not None:
            self.last_run['ach'].append(achievement.key)      # earned right after the crash
            self.save.set()
        elif self.state in ('play', 'dying'):
            self.run_unlocks.append(achievement.key)

    def record_run(self):
        """Write this run to the history of the current mode (called once, when the bird dies)."""
        number = self.stats.get('history_runs', 0) + 1
        self.stats['history_runs'] = number
        entry = {'n': number, 'start': round(self.run_start, 1), 'secs': round(self.run_secs, 1),
                 'score': self.run_score(), 'ach': list(self.run_unlocks), 'best': bool(self.new_best),
                 'mode': self.mode.id}
        self.run_unlocks = []
        self.history.insert(0, entry)
        seen, kept = 0, []
        for e in self.history:                             # keep the newest HISTORY_MAX runs of each mode
            if e['mode'] == entry['mode']:
                seen += 1
                if seen > HISTORY_MAX:
                    continue
            kept.append(e)
        self.history[:] = kept
        self.save.data['history'] = self.history           # written by the save in kill()
        self.last_run = entry

    def history_rect(self):
        return pygame.Rect(44, 10, 28, 28)

    def open_history(self):
        self.view = 'history'
        self.restart_streak = self.quick_streak = 0
        self.hist_entries = [e for e in self.history if e['mode'] == self.mode.id]
        self.hist_items = build_history_items(self.hist_entries)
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

    def weather_rect(self):
        return pygame.Rect(112, 10, 28, 28)

    def profile_rect(self):
        return pygame.Rect(146, 10, 28, 28)

    def open_settings(self):
        self.view = 'settings'
        self.restart_streak = self.quick_streak = 0
        self.set_sel = 0
        self.set_scroll = 0.0
        self.audio.play('swoosh')

    def close_settings(self):
        self.view = 'game'
        self.audio.play('swoosh')

    def settings_layout(self):
        d = self.disp
        width = min(d.width - 32, 520)
        x = (d.width - width) // 2
        view = pygame.Rect(x - 6, 70, width + 12, d.ground_y - 36 - 70)
        items, y = [], 0
        for kind, key, label in SETTINGS_ITEMS:
            height = {'head': 28, 'preview': 50, 'row': 36}[kind]
            items.append((kind, key, label, pygame.Rect(x, view.y + y, width, height)))     # unscrolled position
            y += height + 6
        return {'view': view, 'items': items, 'max_scroll': max(0, y - 6 - view.height)}

    @staticmethod
    def settings_controls(key, rect):
        """Clickable parts of a settings row: {name: rect}."""
        cy = rect.centery - 13
        if key in STEPPER_KEYS:
            plus = pygame.Rect(rect.right - 38, cy, 26, 26)
            return {'plus': plus, 'minus': pygame.Rect(plus.x - 72, cy, 26, 26)}
        if key == 'color':
            return {'color%d' % i: pygame.Rect(rect.right - 12 - 26 * (4 - i) - 6 * (3 - i), cy, 26, 26)
                    for i in range(4)}
        if key in WEATHER_CYCLE_KEYS:
            return {'toggle': pygame.Rect(rect.right - 112, cy, 100, 26)}
        return {'toggle': pygame.Rect(rect.right - 76, cy, 64, 26)}

    def settings_value(self, key):
        if key == 'opacity':
            return self.ghost.settings.values['opacity']
        return self.audio_settings.values['weather' if key == 'w_volume' else key]

    def settings_reveal(self):
        """Scroll so that the selected row is visible."""
        lay = self.settings_layout()
        rows = [item for item in lay['items'] if item[0] == 'row']
        rect, view = rows[self.set_sel][3], lay['view']
        if self.set_sel == 0:
            self.set_scroll = 0.0
        elif rect.top - self.set_scroll < view.top:
            self.set_scroll = rect.top - view.top
        elif rect.bottom - self.set_scroll > view.bottom:
            self.set_scroll = rect.bottom - view.bottom
        self.set_scroll = clamp(self.set_scroll, 0, lay['max_scroll'])

    def scroll_settings(self, dy):
        self.set_scroll = clamp(self.set_scroll + dy, 0, self.settings_layout()['max_scroll'])

    def weather_setting_change(self, key, step=1):
        if key == 'w_volume':
            i = int(clamp(AUDIO_STEPS.index(self.settings_value(key)) + step, 0, len(AUDIO_STEPS) - 1))
            self.audio_settings.set('weather', AUDIO_STEPS[i])
            self.audio.play('wx_discover')                              # hear the new volume
        else:
            self.weather.settings.change(key[2:], step)
            self.audio.play('swoosh')

    def weather_toggle_value(self, key, ghost_settings):
        return self.weather.settings.values[key[2:]] if key.startswith('w_') else ghost_settings.values[key]

    def settings_change(self, key, step=1, index=None):
        if key.startswith('w_'):
            self.weather_setting_change(key, step)
            return
        s = self.ghost.settings
        if key in STEPPER_KEYS:
            steps = GHOST_OPACITY_STEPS if key == 'opacity' else AUDIO_STEPS
            i = int(clamp(steps.index(self.settings_value(key)) + step, 0, len(steps) - 1))
            if key == 'opacity':
                s.set('opacity', steps[i])
            else:
                self.audio_settings.set(key, steps[i])
        elif key == 'color':
            names = [name for name, _ in GHOST_COLORS]
            i = index if index is not None else (names.index(s.values['color']) + step) % len(names)
            s.set('color', names[i])
        else:
            s.set(key, not s.values[key])
        self.audio.play({'master': 'point', 'powerup': 'pu_collect'}.get(key, 'swoosh'))      # hear the new volume

    def on_key_settings(self, key):
        current = SETTINGS_KEYS[self.set_sel]
        if key in (K_ESCAPE, K_BACKSPACE, K_s):
            self.close_settings()
        elif key == K_UP:
            self.set_sel = (self.set_sel - 1) % len(SETTINGS_KEYS)
            self.settings_reveal()
        elif key == K_DOWN:
            self.set_sel = (self.set_sel + 1) % len(SETTINGS_KEYS)
            self.settings_reveal()
        elif key == K_LEFT:
            self.settings_change(current, -1)
        elif key in (K_RIGHT, K_RETURN, K_KP_ENTER, K_SPACE):
            self.settings_change(current, +1)
        elif key == K_PAGEUP:
            self.scroll_settings(-200)
        elif key == K_PAGEDOWN:
            self.scroll_settings(200)

    def click_settings(self, pos):
        if self.icon_rects()[0].collidepoint(pos):                  # the back icon
            self.close_settings()
            return
        lay = self.settings_layout()
        if not lay['view'].collidepoint(pos):
            return
        index = 0
        for kind, key, _, base in lay['items']:
            if kind != 'row':
                continue
            rect = base.move(0, -int(self.set_scroll))
            if rect.collidepoint(pos):
                self.set_sel = index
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
                if key not in STEPPER_KEYS and key != 'color':       # a click anywhere on a switch row
                    self.settings_change(key)
                return
            index += 1

    def draw_settings(self, surface):
        d, f = self.disp, self.font
        lay = self.settings_layout()
        s, view = self.ghost.settings, lay['view']
        self.set_scroll = clamp(self.set_scroll, 0, lay['max_scroll'])
        scroll = int(self.set_scroll)
        surface.blit(self.overlay('dim', (0, 0, 0), 110), (0, 0))
        title = self.fit_text('SETTINGS', d.width - 96, 4, gradient=((255, 226, 92), (244, 128, 36)),
                              outline=DARK, shadow=(60, 40, 52))
        surface.blit(title, title.get_rect(center=(d.width // 2, 40)))
        mouse = pygame.mouse.get_pos()
        row_index = -1
        surface.set_clip(view)
        for kind, key, label, base in lay['items']:
            rect = base.move(0, -scroll)
            if kind == 'row':
                row_index += 1
            if rect.bottom < view.top or rect.top > view.bottom:
                continue
            if kind == 'head':
                best = self.ghost.best
                right = ('BEST %d' % best.score if best else 'EMPTY') if key == 'GHOST REPLAY' else ('%d/%d' % (self.weather.tracker.count, WEATHER_COUNT) if key == 'WEATHER' else 'VOLUME')
                self.draw_header_bar(surface, rect, key, right)             # for a header, 'key' holds the title
            elif kind == 'preview':
                pygame.draw.rect(surface, DARK, rect, border_radius=7)
                pygame.draw.rect(surface, SAND, rect.inflate(-4, -4), border_radius=6)
                skin = self.assets.skins[self.skin_index]
                mid = rect.centery
                you_x, ghost_x = rect.centerx - 70, rect.centerx + 50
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
                    tag = f.render(text, 1, (226, 92, 34))
                    surface.blit(tag, tag.get_rect(midbottom=(x, rect.bottom - 3)))
            else:
                selected = row_index == self.set_sel
                pygame.draw.rect(surface, ORANGE if selected else DARK, rect, border_radius=7)
                pygame.draw.rect(surface, (240, 228, 150) if selected else SAND, rect.inflate(-4, -4), border_radius=6)
                name = f.render(label, 2, WHITE, outline=DARK)
                surface.blit(name, name.get_rect(midleft=(rect.x + 14, rect.centery)))
                parts = self.settings_controls(key, rect)
                if key in STEPPER_KEYS:
                    for sign, part in (('-', parts['minus']), ('+', parts['plus'])):
                        hot = part.collidepoint(mouse)
                        pygame.draw.rect(surface, DARK, part, border_radius=6)
                        pygame.draw.rect(surface, (255, 236, 160) if hot else (198, 189, 120), part.inflate(-4, -4), border_radius=5)
                        mark = f.render(sign, 2, DARK)
                        surface.blit(mark, mark.get_rect(center=part.center))
                    value = f.render('%d' % self.settings_value(key), 2, WHITE, outline=DARK)
                    surface.blit(value, value.get_rect(center=((parts['minus'].right + parts['plus'].x) // 2, rect.centery)))
                elif key == 'color':
                    for index, (cname, rgb) in enumerate(GHOST_COLORS):
                        part = parts['color%d' % index]
                        chosen = cname == s.values['color']
                        pygame.draw.rect(surface, WHITE if chosen else DARK, part, border_radius=6)
                        pygame.draw.rect(surface, rgb, part.inflate(-6, -6) if chosen else part.inflate(-4, -4), border_radius=4)
                elif key in WEATHER_CYCLE_KEYS:
                    part = parts['toggle']
                    pygame.draw.rect(surface, DARK, part, border_radius=8)
                    pygame.draw.rect(surface, (198, 189, 120), part.inflate(-4, -4), border_radius=6)
                    text = f.render(self.weather.settings.values[key[2:]].upper(), 2, DARK)
                    surface.blit(text, text.get_rect(center=part.center))
                else:
                    part, on = parts['toggle'], self.weather_toggle_value(key, s)
                    pygame.draw.rect(surface, DARK, part, border_radius=13)
                    pygame.draw.rect(surface, (110, 200, 90) if on else (150, 138, 142), part.inflate(-4, -4), border_radius=11)
                    knob_x = part.right - 15 if on else part.x + 15
                    pygame.draw.circle(surface, WHITE, (knob_x, part.centery), 8)
                    pygame.draw.circle(surface, DARK, (knob_x, part.centery), 8, 2)
                    text = f.render('ON' if on else 'OFF', 2, WHITE, outline=DARK)
                    where = (text.get_rect(midleft=(part.x + 8, part.centery)) if on
                             else text.get_rect(midright=(part.right - 8, part.centery)))
                    surface.blit(text, where)
        surface.set_clip(None)
        if lay['max_scroll'] > 0:                                   # scrollbar
            track = pygame.Rect(view.right + 2, view.y, 4, view.height)
            pygame.draw.rect(surface, DARK, track, border_radius=2)
            content = view.height + lay['max_scroll']
            thumb_h = max(24, int(view.height * view.height / content))
            thumb_y = view.y + int((view.height - thumb_h) * self.set_scroll / lay['max_scroll'])
            pygame.draw.rect(surface, SAND, (track.x, thumb_y, 4, thumb_h), border_radius=2)
        hint = f.render('ARROWS TO CHANGE - ESC TO GO BACK', 1, (255, 236, 160), outline=DARK)
        surface.blit(hint, hint.get_rect(center=(d.width // 2, d.ground_y - 20)))

    # -- simulation -------------------------------------------------------------
    def scroll_world(self, dx):
        self.ground_offset = (self.ground_offset + dx) % self.assets.ground_w
        self.bg_offset += dx * BG_PARALLAX
        self.backdrop.advance(dx)
        self.weather.scroll(dx)
        self.mode.on_scroll(dx)

    def update(self, dt):
        self.ui_t += dt
        self.update_toast(dt)
        self.profile_ui.update(dt)
        self.profile.flush()                         # writes only when something changed (never per frame)
        self.weather.update_ui(dt)
        if self.view == 'weather':
            self.wcol.update(dt)
        self.mode_screen.update(dt)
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
        self.weather.update(dt)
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

        target = 1.0 if (self.night_target or self.weather.wants_night) else 0.0      # one sky: Night-type weather asks for it
        step = dt / NIGHT_FADE_SECONDS
        self.night_mix += clamp(target - self.night_mix, -step, step)

        if self.state == 'ready':
            self.update_ready(dt)
        elif self.state == 'play':
            self.update_play(dt * self.mode.time_scale())
        elif self.state == 'dying':
            self.update_dying(dt)
        elif self.state == 'over':
            before = self.over_t
            self.over_t += dt
            self.update_over_sounds(before)
        self.particles.update(dt, self.disp.ground_y + 2)
        self.combo.update(dt)
        self.ghost.update(dt)
        self.mode.update(dt)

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
        gravity = GRAVITY * self.mode.gravity_scale()
        for _ in range(steps):
            used += h
            self.ghost.sub = used
            if bird.step(h, gravity):
                self.ceiling_bumps += 1
                self.emit('ceiling', bumps=self.ceiling_bumps)
            for pair in self.pipes:
                pair.advance(speed * h, h)
            self.scroll_world(speed * h)
            self.check_scoring()
            if self.grace <= 0:
                hit = self.find_collision()
                if hit and not self.mode.absorb_hit(hit):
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
                self.mode.count_pipe()
                if pair.amplitude:
                    self.moving_passed += 1
                self.score_pop = 0.2
                self.audio.play('point')
                tier = self.combo.on_pass(pair, self.bird)
                self.ghost.on_pass()
                self.mode.on_pass(pair)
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
        self.mode.on_death()
        score = self.run_score()
        if score > self.best:
            self.new_best = True
            self.mode.store_best(score)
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
        self.profile.on_game_over(score=score, secs=self.run_secs, reason=reason,
                                  combo=self.combo.stats.best_combo, perfects=self.combo.stats.perfects,
                                  pipes=self.score)
        self.profile.flush(durable=True)             # also stores the lifetime counters (atomic write + backup)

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
        kind = medal_for(self.run_score())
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
        self.mode.draw_screen(screen)

        if self.state in ('play', 'dying'):
            self.draw_hud(screen)
        elif self.state == 'ready':
            if self.view == 'achievements':
                self.draw_achievements(screen)
            elif self.view == 'history':
                self.draw_history(screen)
            elif self.view == 'settings':
                self.draw_settings(screen)
            elif self.view == 'weather':
                self.wcol.draw(screen)
            elif self.view == 'profile':
                self.profile_ui.draw(screen)
            elif self.view == 'modes':
                self.draw_ready(screen)
                self.mode_screen.draw(screen)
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
        if self.view == 'game':
            self.weather.draw_hud(screen)
        if self.paused:
            self.draw_pause(screen)
        elif self.resume_cd > 0:
            self.draw_countdown(screen)
        if self.mirror and self.view == 'game':                # the secret parallel world
            screen.blit(pygame.transform.flip(screen, True, False), (0, 0))
        self.draw_phen('screen', screen)
        self.weather.draw_note(screen)
        self.draw_toast(screen)
        self.profile_ui.draw_banner(screen)
        if self.flash > 0:
            screen.blit(self.overlay('flash', WHITE, 190 * self.flash), (0, 0))
        if self.fade > 0:
            screen.blit(self.overlay('fade', (0, 0, 0), 255 * self.fade), (0, 0))
        if self.show_fps:
            text = self.font.render(f'FPS {self.clock.get_fps():.0f}  WX {len(self.weather.scene.active)}', 2, WHITE, outline=DARK)
            screen.blit(text, (8, self.disp.height - text.get_height() - 6))

    def draw_world(self, surface):
        self.backdrop.draw(surface, self.night_mix, self.bg_offset, self.world_t)
        self.weather.draw_back(surface)              # sky mood, sun/moon/aurora..., clouds, fog, back particles
        if self.bird and self.view not in ('achievements', 'history', 'settings', 'weather', 'profile'):
            self.mode.draw_world_back(surface)       # sky effects of a mode: behind the pipes, they stay readable
        self.draw_phen('back', surface)
        for pair in self.pipes:
            pair.draw(surface, self.pipe_art)
        tile, tile_w = self.assets.ground, self.assets.ground_w
        x = -int(self.ground_offset)
        while x < self.disp.width:
            surface.blit(tile, (x, self.disp.ground_y))
            x += tile_w
        self.draw_phen('front', surface)
        self.weather.draw_front(surface)             # front particles + atmosphere, still under the bird
        if self.bird and self.view not in ('achievements', 'history', 'settings', 'weather', 'profile'):
            self.mode.draw_back(surface)             # collectibles, magnet field, afterimages
            self.ghost.draw(surface)                 # under the real bird, never on top of it
            if self.mode.bird_visible():
                self.bird.draw(surface)
            self.mode.draw_front(surface)            # shield bubble, rings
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
        self.draw_digits(surface, self.run_score(), self.disp.width // 2, 50, scale=1 + 0.3 * pop)
        self.combo.draw_hud(surface)
        self.mode.draw_hud(surface)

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
        self.draw_mode_chip(surface)

        banner = self.assets.get_ready
        surface.blit(banner, banner.get_rect(center=(cx, int(play_h * 0.58) + int(4 * math.sin(t * 3)))))

        chip = self.profile_ui.chip_rect()                       # PLAYER PROFILE button (key U)
        self.profile_ui.draw_chip(surface, chip, chip.collidepoint(pygame.mouse.get_pos()))
        if int(t * 1.6) % 2 == 0:
            hint = f.render('PRESS SPACE TO FLAP', 2, WHITE, outline=DARK)
            surface.blit(hint, hint.get_rect(center=(cx, play_h - 30)))
        keys = f.render('C BIRD   M MUTE   P PAUSE', 2, (255, 236, 160), outline=DARK)
        surface.blit(keys, keys.get_rect(center=(cx, play_h - 11)))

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
        shown = self.run_score()
        count_dur = clamp(shown * 0.035, 0.25, 1.0) if shown else 0.0
        done = count_start + count_dur
        return count_start, count_dur, done, done + 0.15

    def button_active(self):
        return self.over_t >= self.over_timeline()[3] + 0.1

    def draw_over(self, surface):
        d, a, f = self.disp, self.assets, self.font
        lay = self.over_layout()
        t, score = self.over_t, self.run_score()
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
            self.profile_ui.draw_run_summary(surface, rect.bottom + 12, be)     # XP earned this run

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

        def weather_glyph(g, color):                    # a sun peeking out behind a cloud
            sun = (255, 214, 80) if color == WHITE else (240, 190, 60)
            pygame.draw.circle(g, sun, (18, 10), 5)
            body = (240, 244, 252) if color == WHITE else (214, 220, 232)
            pygame.draw.circle(g, body, (10, 17), 4)
            pygame.draw.circle(g, body, (15, 15), 5)
            pygame.draw.circle(g, body, (20, 18), 3)
            pygame.draw.rect(g, body, (8, 17, 13, 5))

        if self.view in ('achievements', 'history', 'settings', 'modes', 'weather', 'profile'):
            button(pause_rect, back_glyph)
        elif self.view == 'secret':
            pass
        elif self.state == 'ready':
            button(pause_rect, trophy_glyph)
            button(self.history_rect(), history_glyph)
            button(self.settings_rect(), settings_glyph)
            button(self.weather_rect(), weather_glyph)
            button(self.profile_rect(), self.profile_ui.draw_icon_glyph)
            tip(pause_rect, 'ACHIEVEMENTS - A')
            tip(self.history_rect(), 'HISTORY - H')
            tip(self.settings_rect(), 'SETTINGS - S')
            tip(self.weather_rect(), 'WEATHER - T')
            tip(self.profile_rect(), 'PROFILE - U')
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
        runs = len(self.hist_entries)
        text = 'NO RUNS LOGGED' if not runs else f'{runs} RUN{"" if runs == 1 else "S"} LOGGED'
        if self.mode.id != MODE_DEFAULT:
            text += ' - %s' % self.mode.name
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
        f, history = self.font, self.hist_entries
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
            if self.achievements.queue and not self.profile_ui.banner_active:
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
        pygame.mixer.set_num_channels(16)             # long fanfares must not steal wing/hit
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
