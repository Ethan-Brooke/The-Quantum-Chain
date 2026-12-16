/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_TheFirstSignQuestionsForTheWideRing
title: A preparation list and a decoder using the first sign of the wider ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Breadth-first search from the designated initial eight marks with the two wider updates and the signed turn.
statement: Supply 68 short preparation words and a decision tree querying only first-sign answers on finite suffixes. Each question refers to a separate continuation from the prepared state.
-/
import Definitions.Def_APFSeeker_TheSamePairTurnOnTheSecondSettlingLaw

set_option autoImplicit false

namespace Seeker.Sign189

def prepBlock0 (i : ℕ) : List (Fin 3) :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        [1, 1, 0, 0]
      else
        [1, 1, 0, 0, 0]
    else
      if i < 3 then
        [1, 1, 0, 0, 1]
      else
        [1, 1, 0, 0, 0, 1]
  else
    if i < 6 then
      if i < 5 then
        [1, 1, 0, 1]
      else
        [2, 1, 2, 2]
    else
      if i < 7 then
        [1, 1, 2, 2]
      else
        [1, 2, 2]

def prepBlock1 (i : ℕ) : List (Fin 3) :=
  if i < 12 then
    if i < 10 then
      if i < 9 then
        [2, 2, 1, 2, 2]
      else
        [1, 1, 0, 0, 1, 0]
    else
      if i < 11 then
        [1, 0, 0, 1, 2]
      else
        [1, 0, 2, 2]
  else
    if i < 14 then
      if i < 13 then
        [2, 2, 1, 2, 2, 0, 2, 2]
      else
        [1, 1, 0, 0, 1, 1]
    else
      if i < 15 then
        [1, 0, 0, 1, 2, 0, 0, 2, 2, 2]
      else
        if i < 16 then
          [2, 2, 1, 0, 2, 2]
        else
          [2, 2]

def prepBlock2 (i : ℕ) : List (Fin 3) :=
  if i < 21 then
    if i < 19 then
      if i < 18 then
        [1, 1, 0, 0, 2]
      else
        [1, 1, 0, 0, 0, 2]
    else
      if i < 20 then
        [1, 1, 0, 0, 1, 2]
      else
        [1, 1, 0, 0, 0, 1, 2]
  else
    if i < 23 then
      if i < 22 then
        [1, 1, 0, 1, 2]
      else
        [1, 0, 0]
    else
      if i < 24 then
        [1, 1, 2, 2, 2]
      else
        [1, 2, 2, 2]

def prepBlock3 (i : ℕ) : List (Fin 3) :=
  if i < 29 then
    if i < 27 then
      if i < 26 then
        [1, 1, 0, 0, 1, 0, 2]
      else
        [1, 0, 0, 1, 2, 2]
    else
      if i < 28 then
        [1, 0, 0, 1, 2, 0]
      else
        [2, 2, 1, 2, 2, 2]
  else
    if i < 31 then
      if i < 30 then
        [1, 0, 2, 2, 2]
      else
        [2, 2, 1, 2, 2, 0, 2, 2, 2]
    else
      if i < 32 then
        [1, 0, 0, 1, 2, 0, 0]
      else
        if i < 33 then
          [2, 2, 1, 0, 2, 2, 2]
        else
          [2, 2, 2]

def prepBlock4 (i : ℕ) : List (Fin 3) :=
  if i < 38 then
    if i < 36 then
      if i < 35 then
        [1, 1, 0, 2]
      else
        [1, 1, 0, 0, 0, 2, 2, 2]
    else
      if i < 37 then
        [1, 1, 0, 0, 1, 2, 2, 2]
      else
        [1, 1, 0, 0, 0, 1, 2, 2, 2]
  else
    if i < 40 then
      if i < 39 then
        [1, 1, 1, 1]
      else
        [2, 1, 2]
    else
      if i < 41 then
        [1, 1, 2]
      else
        [1, 2]

def prepBlock5 (i : ℕ) : List (Fin 3) :=
  if i < 46 then
    if i < 44 then
      if i < 43 then
        [1, 1, 0, 1, 0]
      else
        [1, 0, 0, 1]
    else
      if i < 45 then
        [1, 0, 2]
      else
        [2, 2, 1, 2, 2, 0, 2]
  else
    if i < 48 then
      if i < 47 then
        [2, 2, 1, 0, 2]
      else
        [1, 0, 0, 1, 2, 0, 2, 2]
    else
      if i < 49 then
        [1, 0, 0, 1, 2, 0, 0, 2, 2]
      else
        if i < 50 then
          [2, 2, 1, 2]
        else
          [2]

def prepBlock6 (i : ℕ) : List (Fin 3) :=
  if i < 55 then
    if i < 53 then
      if i < 52 then
        [1, 1, 0]
      else
        [1, 1, 0, 0, 0, 2, 2]
    else
      if i < 54 then
        [1, 1, 0, 0, 1, 2, 2]
      else
        [1, 1, 0, 0, 0, 1, 2, 2]
  else
    if i < 57 then
      if i < 56 then
        [1, 1, 1]
      else
        [2, 1]
    else
      if i < 58 then
        [1, 1]
      else
        [1]

def prepBlock7 (i : ℕ) : List (Fin 3) :=
  if i < 63 then
    if i < 61 then
      if i < 60 then
        [1, 1, 2, 2, 0]
      else
        [1, 2, 2, 1]
    else
      if i < 62 then
        [1, 0]
      else
        [2, 2, 1, 2, 2, 0]
  else
    if i < 65 then
      if i < 64 then
        [2, 2, 1, 0]
      else
        [1, 0, 0, 1, 2, 0, 2]
    else
      if i < 66 then
        [1, 0, 0, 1, 2, 0, 0, 2]
      else
        if i < 67 then
          [2, 2, 1]
        else
          []

def prepAt (i : ℕ) : List (Fin 3) :=
  if i < 34 then
    if i < 17 then
      if i < 8 then
        prepBlock0 i
      else
        prepBlock1 i
    else
      if i < 25 then
        prepBlock2 i
      else
        prepBlock3 i
  else
    if i < 51 then
      if i < 42 then
        prepBlock4 i
      else
        prepBlock5 i
    else
      if i < 59 then
        prepBlock6 i
      else
        prepBlock7 i

def readBlock0 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0, 0, 0] then
    if f [0] then
      if f [0, 0, 0, 0] then
        67
      else
        66
    else
      if f [2, 2, 0, 0] then
        65
      else
        64
  else
    if f [2, 2, 0, 0] then
      if f [0] then
        63
      else
        if f [2, 2, 0, 0, 2] then
          62
        else
          61
    else
      if f [2, 2, 0, 0, 2] then
        60
      else
        59

def readBlock1 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0] then
    if f [0, 2] then
      if f [0, 0, 0] then
        58
      else
        57
    else
      if f [0, 0, 0] then
        56
      else
        55
  else
    if f [2, 2, 0, 0, 2] then
      if f [0, 0, 0] then
        54
      else
        53
    else
      if f [1, 0, 2, 0, 0] then
        52
      else
        51

def readBlock2 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0, 0, 0] then
    if f [0] then
      if f [2, 0, 0] then
        50
      else
        49
    else
      if f [2, 0, 0] then
        48
      else
        47
  else
    if f [2, 0, 0] then
      if f [0] then
        46
      else
        if f [2, 0, 0, 2] then
          45
        else
          44
    else
      if f [2, 0, 0, 2] then
        43
      else
        42

def readBlock3 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0] then
    if f [0, 2] then
      if f [0, 0, 0] then
        41
      else
        40
    else
      if f [0, 0, 0] then
        39
      else
        38
  else
    if f [2, 0, 0, 2] then
      if f [0, 0, 0] then
        37
      else
        36
    else
      if f [1, 0, 2, 0, 0] then
        35
      else
        34

def readBlock4 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0, 0] then
    if f [0] then
      if f [2, 0, 0, 0] then
        33
      else
        32
    else
      if f [0, 0, 0] then
        31
      else
        if f [0, 0, 2] then
          30
        else
          29
  else
    if f [0, 0, 0] then
      if f [0] then
        28
      else
        27
    else
      if f [0, 0, 2] then
        26
      else
        25

def readBlock5 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0] then
    if f [0, 2] then
      if f [2, 0, 0, 0] then
        24
      else
        23
    else
      if f [0, 2, 0, 0] then
        22
      else
        21
  else
    if f [0, 0, 2] then
      if f [0, 0, 0] then
        20
      else
        19
    else
      if f [1, 0, 0, 0] then
        18
      else
        17

def readBlock6 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0, 0, 0] then
    if f [0] then
      if f [0, 0, 0, 0, 0] then
        16
      else
        15
    else
      if f [0, 0] then
        14
      else
        13
  else
    if f [0, 0] then
      if f [0, 0, 2] then
        12
      else
        11
    else
      if f [0, 0, 2] then
        10
      else
        9

def readBlock7 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0] then
    if f [0, 2] then
      if f [2, 2, 0, 0] then
        8
      else
        if f [0, 2, 2, 0, 0] then
          7
        else
          6
    else
      if f [0, 2, 0, 0] then
        5
      else
        4
  else
    if f [0, 0, 2] then
      if f [0, 0, 0] then
        3
      else
        2
    else
      if f [1, 0, 0, 0] then
        1
      else
        0

def readBack (f : List (Fin 3) → Bool) : ℕ :=
  if f [] then
    if f [2] then
      if f [0, 0] then
        readBlock0 f
      else
        readBlock1 f
    else
      if f [0, 0] then
        readBlock2 f
      else
        readBlock3 f
  else
    if f [2] then
      if f [2, 0, 0] then
        readBlock4 f
      else
        readBlock5 f
    else
      if f [0, 0, 0, 0] then
        readBlock6 f
      else
        readBlock7 f

end Seeker.Sign189
