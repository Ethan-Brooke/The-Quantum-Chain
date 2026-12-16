/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_ThePreparationAndSignTestsForTheServedRing
title: A preparation list and a decoder using the first sign of the served ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Breadth-first search from the designated initial eight marks with the original three operations.
statement: Supply 132 short preparation words and a decision tree querying only first-sign answers on finite suffixes. Each question refers to a separate continuation from the prepared state.
-/
import Definitions.Def_APFSeeker_TheTwoSignsAsTheOnlyContactsOfTheServedRing

set_option autoImplicit false

namespace Seeker.Origin188

def prepBlock0 (i : ℕ) : List (Fin 3) :=
  if i < 8 then
    if i < 4 then
      if i < 2 then
        if i < 1 then
          [2, 0, 2, 0, 0]
        else
          [1, 1, 0, 0, 0, 0]
      else
        if i < 3 then
          [1, 1, 0, 0, 0, 1]
        else
          [1, 1, 1, 0, 2]
    else
      if i < 6 then
        if i < 5 then
          [1, 1, 0, 0, 0]
        else
          [1, 0, 0, 2, 2, 0, 2]
      else
        if i < 7 then
          [1, 1, 0, 0, 0, 0, 0]
        else
          [1, 1, 0, 0, 0, 0, 1]
  else
    if i < 12 then
      if i < 10 then
        if i < 9 then
          [1, 1, 0, 0, 2]
        else
          [1, 1, 1, 1, 2]
      else
        if i < 11 then
          [2, 0, 2, 2]
        else
          [1, 1, 0, 2, 2]
    else
      if i < 14 then
        if i < 13 then
          [1, 0, 0, 2, 2]
        else
          [1, 1, 2, 2]
      else
        if i < 15 then
          [2, 2, 0, 2, 2]
        else
          [1, 2, 2]

def prepBlock1 (i : ℕ) : List (Fin 3) :=
  if i < 24 then
    if i < 20 then
      if i < 18 then
        if i < 17 then
          [2, 0, 2, 2, 0, 2]
        else
          [1, 2, 2, 0, 2, 2]
      else
        if i < 19 then
          [1, 1, 1, 1, 2, 2, 0, 2]
        else
          [1, 1, 2, 2, 2, 0, 2, 2]
    else
      if i < 22 then
        if i < 21 then
          [2, 0, 0, 0, 1, 2]
        else
          [2, 0, 0, 2]
      else
        if i < 23 then
          [1, 2, 2, 2, 0, 2, 2]
        else
          [1, 0, 2, 2]
  else
    if i < 28 then
      if i < 26 then
        if i < 25 then
          [1, 1, 0, 0, 0, 1, 0]
        else
          [1, 1, 0, 0, 0, 1, 1]
      else
        if i < 27 then
          [1, 1, 0, 0, 0, 1, 2, 0]
        else
          [2, 0, 0, 0, 1, 2, 2, 0, 2, 2, 2]
    else
      if i < 30 then
        if i < 29 then
          [1, 0, 2, 2, 2, 0, 2, 2]
        else
          [2, 0, 2, 2, 0, 2, 0, 1]
      else
        if i < 31 then
          [1, 0, 0, 0, 2]
        else
          if i < 32 then
            [1, 2, 2, 0, 2, 2, 0, 1, 0, 2, 2, 2]
          else
            [2, 2]

def prepBlock2 (i : ℕ) : List (Fin 3) :=
  if i < 41 then
    if i < 37 then
      if i < 35 then
        if i < 34 then
          [2, 0, 2, 0, 0, 2]
        else
          [1, 1, 0, 0, 0, 0, 2]
      else
        if i < 36 then
          [1, 1, 0, 0, 0, 1, 2]
        else
          [1, 1, 1, 0, 2, 2]
    else
      if i < 39 then
        if i < 38 then
          [1, 1, 0, 0, 0, 2]
        else
          [1, 0, 0, 2, 2, 0, 2, 2]
      else
        if i < 40 then
          [2, 0, 2, 2, 0, 2, 0]
        else
          [2, 0, 2, 2, 0, 2, 1]
  else
    if i < 45 then
      if i < 43 then
        if i < 42 then
          [1, 2, 2, 0, 0]
        else
          [1, 1, 1, 1, 2, 2]
      else
        if i < 44 then
          [2, 0, 0, 0]
        else
          [1, 1, 0, 2, 2, 2]
    else
      if i < 47 then
        if i < 46 then
          [2, 2, 0, 0, 0]
        else
          [1, 1, 2, 2, 2]
      else
        if i < 48 then
          [2, 2, 0, 2, 2, 2]
        else
          [1, 2, 2, 2]

def prepBlock3 (i : ℕ) : List (Fin 3) :=
  if i < 57 then
    if i < 53 then
      if i < 51 then
        if i < 50 then
          [2, 0, 2, 2, 0, 2, 2]
        else
          [1, 2, 2, 0, 2, 2, 2]
      else
        if i < 52 then
          [1, 1, 1, 1, 2, 2, 0, 2, 2]
        else
          [1, 1, 2, 2, 2, 0, 2, 2, 2]
    else
      if i < 55 then
        if i < 54 then
          [2, 0, 0, 0, 1, 2, 2]
        else
          [2, 0, 0, 2, 2]
      else
        if i < 56 then
          [1, 2, 2, 2, 0, 2, 2, 2]
        else
          [1, 0, 2, 2, 2]
  else
    if i < 61 then
      if i < 59 then
        if i < 58 then
          [1, 2, 2, 0, 2, 2, 0]
        else
          [1, 2, 2, 0, 2, 2, 1]
      else
        if i < 60 then
          [1, 2, 2, 0, 2, 2, 2, 0]
        else
          [2, 0, 0, 0, 1, 2, 2, 0]
    else
      if i < 63 then
        if i < 62 then
          [1, 0, 2, 2, 2, 0, 2, 2, 2]
        else
          [1, 2, 2, 0, 2, 2, 0, 1]
      else
        if i < 64 then
          [1, 0, 0, 0, 2, 2]
        else
          if i < 65 then
            [1, 2, 2, 0, 2, 2, 0, 1, 0]
          else
            [2, 2, 2]

def prepBlock4 (i : ℕ) : List (Fin 3) :=
  if i < 74 then
    if i < 70 then
      if i < 68 then
        if i < 67 then
          [2, 0, 2, 0]
        else
          [1, 1, 0, 0, 0, 0, 2, 2, 2]
      else
        if i < 69 then
          [1, 1, 0, 0, 0, 1, 2, 2, 2]
        else
          [1, 1, 1, 0]
    else
      if i < 72 then
        if i < 71 then
          [1, 0, 0, 2, 0]
        else
          [1, 0, 0, 2, 2, 0]
      else
        if i < 73 then
          [2, 0, 2, 2, 0, 2, 0, 2, 2]
        else
          [2, 0, 2, 2, 0, 2, 1, 2, 2]
  else
    if i < 78 then
      if i < 76 then
        if i < 75 then
          [1, 1, 0, 0]
        else
          [1, 1, 1, 1]
      else
        if i < 77 then
          [2, 0, 2]
        else
          [1, 1, 0, 2]
    else
      if i < 80 then
        if i < 79 then
          [1, 0, 0, 2]
        else
          [2, 2, 0, 2]
      else
        if i < 81 then
          [1, 1, 2]
        else
          [1, 2]

def prepBlock5 (i : ℕ) : List (Fin 3) :=
  if i < 90 then
    if i < 86 then
      if i < 84 then
        if i < 83 then
          [2, 0, 2, 2, 0]
        else
          [1, 2, 2, 0, 2, 2, 0, 2, 2]
      else
        if i < 85 then
          [1, 2, 2, 0, 2]
        else
          [1, 2, 2, 0, 2, 2, 1, 2, 2]
    else
      if i < 88 then
        if i < 87 then
          [1, 1, 1, 1, 2, 2, 0]
        else
          [1, 1, 0, 2, 2, 2, 0]
      else
        if i < 89 then
          [1, 1, 2, 2, 2, 0, 2]
        else
          [2, 0, 0, 0, 1, 2, 2, 0, 2, 2]
  else
    if i < 94 then
      if i < 92 then
        if i < 91 then
          [1, 0, 2, 2, 2, 0, 2]
        else
          [2, 0, 0, 0, 1]
      else
        if i < 93 then
          [2, 0, 0]
        else
          [1, 2, 2, 2, 0, 2]
    else
      if i < 96 then
        if i < 95 then
          [1, 0, 2]
        else
          [1, 2, 2, 0, 2, 2, 0, 1, 2, 2]
      else
        if i < 97 then
          [1, 0, 0, 0]
        else
          if i < 98 then
            [1, 2, 2, 0, 2, 2, 0, 1, 0, 2, 2]
          else
            [2]

def prepBlock6 (i : ℕ) : List (Fin 3) :=
  if i < 107 then
    if i < 103 then
      if i < 101 then
        if i < 100 then
          [2, 2, 0, 2, 0]
        else
          [1, 1, 0, 0, 0, 0, 2, 2]
      else
        if i < 102 then
          [1, 1, 0, 0, 0, 1, 2, 2]
        else
          [1, 1, 1, 0, 2, 2, 2]
    else
      if i < 105 then
        if i < 104 then
          [1, 1, 0, 0, 0, 2, 2]
        else
          [1, 0, 0, 2, 2, 0, 2, 2, 2]
      else
        if i < 106 then
          [2, 0, 2, 2, 0, 2, 0, 2]
        else
          [2, 0, 2, 2, 0, 2, 1, 2]
  else
    if i < 111 then
      if i < 109 then
        if i < 108 then
          [1, 2, 2, 0, 0, 2]
        else
          [1, 1, 1]
      else
        if i < 110 then
          [1, 1, 0]
        else
          [2, 0]
    else
      if i < 113 then
        if i < 112 then
          [1, 0, 0]
        else
          [2, 2, 0]
      else
        if i < 114 then
          [1, 1]
        else
          [1]

def prepBlock7 (i : ℕ) : List (Fin 3) :=
  if i < 123 then
    if i < 119 then
      if i < 117 then
        if i < 116 then
          [2, 2, 0, 2, 2, 0]
        else
          [1, 2, 2, 0]
      else
        if i < 118 then
          [1, 1, 1, 1, 2, 2, 0, 2, 2, 2]
        else
          [1, 1, 2, 2, 2, 0]
    else
      if i < 121 then
        if i < 120 then
          [1, 2, 2, 0, 2, 2, 0, 2]
        else
          [1, 2, 2, 0, 2, 2, 1, 2]
      else
        if i < 122 then
          [1, 2, 2, 0, 2, 2, 2, 0, 2]
        else
          [2, 0, 0, 0, 1, 2, 2, 0, 2]
  else
    if i < 127 then
      if i < 125 then
        if i < 124 then
          [1, 0, 2, 2, 2, 0]
        else
          [1, 2, 2, 2, 1]
      else
        if i < 126 then
          [2, 2, 0, 0]
        else
          [1, 2, 2, 2, 0]
    else
      if i < 129 then
        if i < 128 then
          [1, 0]
        else
          [1, 2, 2, 0, 2, 2, 0, 1, 2]
      else
        if i < 130 then
          [1, 0, 0, 0, 2, 2, 2]
        else
          if i < 131 then
            [1, 2, 2, 0, 2, 2, 0, 1, 0, 2]
          else
            []

def prepAt (i : ℕ) : List (Fin 3) :=
  if i < 66 then
    if i < 33 then
      if i < 16 then
        prepBlock0 i
      else
        prepBlock1 i
    else
      if i < 49 then
        prepBlock2 i
      else
        prepBlock3 i
  else
    if i < 99 then
      if i < 82 then
        prepBlock4 i
      else
        prepBlock5 i
    else
      if i < 115 then
        prepBlock6 i
      else
        prepBlock7 i

def readBlock0 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0, 0] then
    if f [0, 0, 0] then
      if f [0] then
        131
      else
        if f [2, 2, 0, 0] then
          if f [2, 2, 0, 0, 2] then
            130
          else
            129
        else
          128
    else
      if f [0] then
        127
      else
        if f [2, 2, 0, 0] then
          if f [2, 2, 0, 0, 2] then
            126
          else
            125
        else
          124
  else
    if f [0, 0, 0] then
      if f [2, 2, 1, 0] then
        if f [0] then
          123
        else
          if f [2, 2, 0, 0, 2] then
            122
          else
            121
      else
        if f [2, 2, 0, 0, 2] then
          120
        else
          119
    else
      if f [2, 2, 1, 0] then
        if f [2, 2, 0, 0, 2] then
          118
        else
          117
      else
        if f [2, 2, 0, 0, 2] then
          116
        else
          115

def readBlock1 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0] then
    if f [0, 2] then
      if f [0, 0] then
        if f [0, 0, 0] then
          114
        else
          113
      else
        112
    else
      if f [0, 0, 0] then
        if f [2, 2, 1, 0] then
          111
        else
          110
      else
        if f [2, 2, 1, 0] then
          109
        else
          108
  else
    if f [0, 0, 0] then
      if f [0, 2, 0, 0, 0] then
        if f [2, 2, 1, 0] then
          107
        else
          if f [2, 2, 0, 0, 2] then
            106
          else
            105
      else
        if f [0, 2] then
          104
        else
          103
    else
      if f [2, 2, 1, 0] then
        102
      else
        if f [0, 2, 0, 0, 0] then
          if f [2, 2, 0, 0, 2] then
            101
          else
            100
        else
          99

def readBlock2 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0, 0] then
    if f [2, 2, 0, 0, 0] then
      if f [0] then
        98
      else
        if f [2, 0, 0] then
          if f [2, 0, 0, 2] then
            97
          else
            96
        else
          95
    else
      if f [0] then
        94
      else
        if f [2, 0, 0] then
          if f [2, 0, 0, 2] then
            93
          else
            92
        else
          91
  else
    if f [2, 1, 0] then
      if f [2, 0, 0, 2] then
        if f [0] then
          90
        else
          if f [2, 2, 0, 0, 0] then
            89
          else
            88
      else
        if f [2, 2, 0, 0, 0] then
          87
        else
          86
    else
      if f [2, 0, 0, 2] then
        if f [2, 2, 0, 0, 0] then
          85
        else
          84
      else
        if f [2, 2, 0, 0, 0] then
          83
        else
          82

def readBlock3 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0] then
    if f [0, 2] then
      if f [0, 0] then
        if f [2, 2, 0, 0, 0] then
          81
        else
          80
      else
        79
    else
      if f [2, 1, 0] then
        if f [2, 2, 0, 0, 0] then
          78
        else
          77
      else
        if f [2, 2, 0, 0, 0] then
          76
        else
          75
  else
    if f [2, 2, 0, 0, 0] then
      if f [0, 2, 0, 0, 0] then
        if f [2, 1, 0] then
          74
        else
          if f [2, 0, 0, 2] then
            73
          else
            72
      else
        if f [0, 2] then
          71
        else
          70
    else
      if f [2, 1, 0] then
        69
      else
        if f [2, 0, 0, 2] then
          68
        else
          if f [0, 2, 0, 0, 0] then
            67
          else
            66

def readBlock4 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0, 0, 0] then
    if f [2, 0, 0] then
      if f [0] then
        65
      else
        if f [0, 0] then
          if f [2, 2, 2, 0, 0, 2] then
            64
          else
            63
        else
          62
    else
      if f [1, 0] then
        if f [0] then
          61
        else
          if f [2, 2, 2, 0, 0, 2] then
            60
          else
            59
      else
        if f [2, 2, 2, 0, 0, 2] then
          58
        else
          57
  else
    if f [2, 0, 0] then
      if f [0] then
        56
      else
        if f [0, 0] then
          if f [0, 0, 2] then
            55
          else
            54
        else
          53
    else
      if f [1, 0] then
        if f [0, 0, 2] then
          52
        else
          51
      else
        if f [0, 0, 2] then
          50
        else
          49

def readBlock5 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0] then
    if f [0, 2] then
      if f [0, 0, 0] then
        if f [2, 0, 0] then
          48
        else
          47
      else
        46
    else
      if f [1, 0] then
        if f [0, 0, 0] then
          45
        else
          44
      else
        if f [0, 0, 0] then
          43
        else
          42
  else
    if f [0, 0, 0] then
      if f [0, 2, 0, 0, 0] then
        if f [1, 0] then
          41
        else
          if f [2, 2, 2, 0, 0, 2] then
            40
          else
            39
      else
        if f [0, 2] then
          38
        else
          37
    else
      if f [1, 0] then
        36
      else
        if f [0, 0, 2] then
          35
        else
          if f [0, 2, 0, 0, 0] then
            34
          else
            33

def readBlock6 (f : List (Fin 3) → Bool) : ℕ :=
  if f [2, 0, 0, 0] then
    if f [2, 2, 0, 0] then
      if f [0] then
        32
      else
        if f [0, 0] then
          if f [0, 0, 2] then
            31
          else
            30
        else
          29
    else
      if f [1, 0] then
        if f [0] then
          28
        else
          if f [0, 0, 2] then
            27
          else
            26
      else
        if f [0, 0, 2] then
          25
        else
          24
  else
    if f [2, 2, 0, 0] then
      if f [0] then
        23
      else
        if f [0, 0] then
          if f [0, 0, 2] then
            22
          else
            21
        else
          20
    else
      if f [1, 0] then
        if f [0, 0, 2] then
          19
        else
          18
      else
        if f [0, 0, 2] then
          17
        else
          16

def readBlock7 (f : List (Fin 3) → Bool) : ℕ :=
  if f [0] then
    if f [0, 2] then
      if f [2, 0, 0, 0] then
        if f [2, 2, 0, 0] then
          15
        else
          14
      else
        13
    else
      if f [1, 0] then
        if f [2, 0, 0, 0] then
          12
        else
          11
      else
        if f [2, 0, 0, 0] then
          10
        else
          9
  else
    if f [2, 0, 0, 0] then
      if f [0, 2, 0, 0, 0] then
        if f [1, 0] then
          8
        else
          if f [0, 0, 2] then
            7
          else
            6
      else
        if f [0, 2] then
          5
        else
          4
    else
      if f [1, 0] then
        3
      else
        if f [0, 0, 2] then
          2
        else
          if f [0, 2, 0, 0, 0] then
            1
          else
            0

def readBack (f : List (Fin 3) → Bool) : ℕ :=
  if f [] then
    if f [2] then
      if f [0, 0, 0, 0] then
        readBlock0 f
      else
        readBlock1 f
    else
      if f [0, 0, 0, 0] then
        readBlock2 f
      else
        readBlock3 f
  else
    if f [2] then
      if f [0, 0, 0, 0] then
        readBlock4 f
      else
        readBlock5 f
    else
      if f [0, 0, 0, 0] then
        readBlock6 f
      else
        readBlock7 f

end Seeker.Origin188
