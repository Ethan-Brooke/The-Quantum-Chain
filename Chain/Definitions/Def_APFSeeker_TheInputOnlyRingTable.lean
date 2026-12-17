/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_TheInputOnlyRingTable
title: A finite table for the two output signs with only changes of input
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original low and high operations and the held start, with the separate rotation omitted.
statement: The table gives a proposed closed set of 59 states and 25 labels for predicting both output signs. The theorem file checks the transitions on the original operations.
-/
import Definitions.Def_APFSeeker_TheTwoSignsAsTheOnlyContactsOfTheServedRing

set_option autoImplicit false

namespace Seeker.Origin188.InputOnly

def cmd (b : Bool) : Fin 3 := if b then 1 else 0

def outputs (x : Gates) : Bool × Bool := (x 3, x 7)

def observation (u : List Bool) : Bool × Bool :=
  outputs (run (Seeker.Interface149.eight 0) (u.map cmd))

def mask (i : Fin 59) : ℕ :=
  if i.val < 29 then
    if i.val < 14 then
      if i.val < 7 then
        if i.val < 3 then
          if i.val < 1 then
            73
          else
            if i.val < 2 then
              72
            else
              75
        else
          if i.val < 5 then
            if i.val < 4 then
              74
            else
              9
          else
            if i.val < 6 then
              8
            else
              11
      else
        if i.val < 10 then
          if i.val < 8 then
            10
          else
            if i.val < 9 then
              217
            else
              200
        else
          if i.val < 12 then
            if i.val < 11 then
              219
            else
              202
          else
            if i.val < 13 then
              153
            else
              136
    else
      if i.val < 21 then
        if i.val < 17 then
          if i.val < 15 then
            155
          else
            if i.val < 16 then
              138
            else
              0
        else
          if i.val < 19 then
            if i.val < 18 then
              144
            else
              128
          else
            if i.val < 20 then
              154
            else
              255
      else
        if i.val < 25 then
          if i.val < 23 then
            if i.val < 22 then
              238
            else
              150
          else
            if i.val < 24 then
              134
            else
              190
        else
          if i.val < 27 then
            if i.val < 26 then
              174
            else
              146
          else
            if i.val < 28 then
              130
            else
              148
  else
    if i.val < 44 then
      if i.val < 36 then
        if i.val < 32 then
          if i.val < 30 then
            132
          else
            if i.val < 31 then
              180
            else
              164
        else
          if i.val < 34 then
            if i.val < 33 then
              16
            else
              20
          else
            if i.val < 35 then
              4
            else
              52
      else
        if i.val < 40 then
          if i.val < 38 then
            if i.val < 37 then
              36
            else
              215
          else
            if i.val < 39 then
              198
            else
              213
        else
          if i.val < 42 then
            if i.val < 41 then
              196
            else
              245
          else
            if i.val < 43 then
              228
            else
              85
    else
      if i.val < 51 then
        if i.val < 47 then
          if i.val < 45 then
            68
          else
            if i.val < 46 then
              117
            else
              100
        else
          if i.val < 49 then
            if i.val < 48 then
              65
            else
              64
          else
            if i.val < 50 then
              101
            else
              105
      else
        if i.val < 55 then
          if i.val < 53 then
            if i.val < 52 then
              104
            else
              111
          else
            if i.val < 54 then
              110
            else
              97
        else
          if i.val < 57 then
            if i.val < 56 then
              96
            else
              1
          else
            if i.val < 58 then
              249
            else
              232

def low (i : Fin 59) : Fin 59 :=
  if i.val < 29 then
    if i.val < 14 then
      if i.val < 7 then
        if i.val < 3 then
          if i.val < 1 then
            0
          else
            if i.val < 2 then
              2
            else
              4
        else
          if i.val < 5 then
            if i.val < 4 then
              6
            else
              8
          else
            if i.val < 6 then
              10
            else
              12
      else
        if i.val < 10 then
          if i.val < 8 then
            14
          else
            if i.val < 9 then
              16
            else
              7
        else
          if i.val < 12 then
            if i.val < 11 then
              16
            else
              7
          else
            if i.val < 13 then
              17
            else
              19
    else
      if i.val < 21 then
        if i.val < 17 then
          if i.val < 15 then
            17
          else
            if i.val < 16 then
              19
            else
              20
        else
          if i.val < 19 then
            if i.val < 18 then
              22
            else
              24
          else
            if i.val < 20 then
              26
            else
              16
      else
        if i.val < 25 then
          if i.val < 23 then
            if i.val < 22 then
              16
            else
              28
          else
            if i.val < 24 then
              30
            else
              32
        else
          if i.val < 27 then
            if i.val < 26 then
              32
            else
              22
          else
            if i.val < 28 then
              24
            else
              28
  else
    if i.val < 44 then
      if i.val < 36 then
        if i.val < 32 then
          if i.val < 30 then
            30
          else
            if i.val < 31 then
              33
            else
              35
        else
          if i.val < 34 then
            if i.val < 33 then
              37
            else
              39
          else
            if i.val < 35 then
              41
            else
              43
      else
        if i.val < 40 then
          if i.val < 38 then
            if i.val < 37 then
              45
            else
              16
          else
            if i.val < 39 then
              36
            else
              16
        else
          if i.val < 42 then
            if i.val < 41 then
              36
            else
              16
          else
            if i.val < 43 then
              36
            else
              47
    else
      if i.val < 51 then
        if i.val < 47 then
          if i.val < 45 then
            49
          else
            if i.val < 46 then
              47
            else
              49
        else
          if i.val < 49 then
            if i.val < 48 then
              50
            else
              52
          else
            if i.val < 50 then
              54
            else
              0
      else
        if i.val < 55 then
          if i.val < 53 then
            if i.val < 52 then
              2
            else
              56
          else
            if i.val < 54 then
              56
            else
              50
        else
          if i.val < 57 then
            if i.val < 56 then
              52
            else
              57
          else
            if i.val < 58 then
              16
            else
              7

def high (i : Fin 59) : Fin 59 :=
  if i.val < 29 then
    if i.val < 14 then
      if i.val < 7 then
        if i.val < 3 then
          if i.val < 1 then
            1
          else
            if i.val < 2 then
              3
            else
              5
        else
          if i.val < 5 then
            if i.val < 4 then
              7
            else
              9
          else
            if i.val < 6 then
              11
            else
              13
      else
        if i.val < 10 then
          if i.val < 8 then
            15
          else
            if i.val < 9 then
              16
            else
              7
        else
          if i.val < 12 then
            if i.val < 11 then
              16
            else
              7
          else
            if i.val < 13 then
              18
            else
              15
    else
      if i.val < 21 then
        if i.val < 17 then
          if i.val < 15 then
            18
          else
            if i.val < 16 then
              15
            else
              21
        else
          if i.val < 19 then
            if i.val < 18 then
              23
            else
              25
          else
            if i.val < 20 then
              27
            else
              16
      else
        if i.val < 25 then
          if i.val < 23 then
            if i.val < 22 then
              16
            else
              29
          else
            if i.val < 24 then
              31
            else
              16
        else
          if i.val < 27 then
            if i.val < 26 then
              16
            else
              23
          else
            if i.val < 28 then
              25
            else
              29
  else
    if i.val < 44 then
      if i.val < 36 then
        if i.val < 32 then
          if i.val < 30 then
            31
          else
            if i.val < 31 then
              34
            else
              36
        else
          if i.val < 34 then
            if i.val < 33 then
              38
            else
              40
          else
            if i.val < 35 then
              42
            else
              44
      else
        if i.val < 40 then
          if i.val < 38 then
            if i.val < 37 then
              46
            else
              16
          else
            if i.val < 39 then
              36
            else
              16
        else
          if i.val < 42 then
            if i.val < 41 then
              36
            else
              16
          else
            if i.val < 43 then
              36
            else
              48
    else
      if i.val < 51 then
        if i.val < 47 then
          if i.val < 45 then
            46
          else
            if i.val < 46 then
              48
            else
              46
        else
          if i.val < 49 then
            if i.val < 48 then
              51
            else
              53
          else
            if i.val < 50 then
              55
            else
              1
      else
        if i.val < 55 then
          if i.val < 53 then
            if i.val < 52 then
              3
            else
              16
          else
            if i.val < 54 then
              16
            else
              51
        else
          if i.val < 57 then
            if i.val < 56 then
              53
            else
              58
          else
            if i.val < 58 then
              16
            else
              7

def tag (i : Fin 59) : Fin 25 :=
  if i.val < 29 then
    if i.val < 14 then
      if i.val < 7 then
        if i.val < 3 then
          if i.val < 1 then
            0
          else
            if i.val < 2 then
              1
            else
              2
        else
          if i.val < 5 then
            if i.val < 4 then
              3
            else
              4
          else
            if i.val < 6 then
              4
            else
              5
      else
        if i.val < 10 then
          if i.val < 8 then
            5
          else
            if i.val < 9 then
              6
            else
              7
        else
          if i.val < 12 then
            if i.val < 11 then
              6
            else
              7
          else
            if i.val < 13 then
              8
            else
              9
    else
      if i.val < 21 then
        if i.val < 17 then
          if i.val < 15 then
            8
          else
            if i.val < 16 then
              9
            else
              10
        else
          if i.val < 19 then
            if i.val < 18 then
              11
            else
              12
          else
            if i.val < 20 then
              8
            else
              6
      else
        if i.val < 25 then
          if i.val < 23 then
            if i.val < 22 then
              6
            else
              11
          else
            if i.val < 24 then
              13
            else
              14
        else
          if i.val < 27 then
            if i.val < 26 then
              14
            else
              11
          else
            if i.val < 28 then
              12
            else
              11
  else
    if i.val < 44 then
      if i.val < 36 then
        if i.val < 32 then
          if i.val < 30 then
            13
          else
            if i.val < 31 then
              15
            else
              16
        else
          if i.val < 34 then
            if i.val < 33 then
              17
            else
              17
          else
            if i.val < 35 then
              17
            else
              18
      else
        if i.val < 40 then
          if i.val < 38 then
            if i.val < 37 then
              18
            else
              19
          else
            if i.val < 39 then
              16
            else
              19
        else
          if i.val < 42 then
            if i.val < 41 then
              16
            else
              19
          else
            if i.val < 43 then
              16
            else
              20
    else
      if i.val < 51 then
        if i.val < 47 then
          if i.val < 45 then
            18
          else
            if i.val < 46 then
              20
            else
              18
        else
          if i.val < 49 then
            if i.val < 48 then
              21
            else
              22
          else
            if i.val < 50 then
              20
            else
              0
      else
        if i.val < 55 then
          if i.val < 53 then
            if i.val < 52 then
              1
            else
              23
          else
            if i.val < 54 then
              23
            else
              21
        else
          if i.val < 57 then
            if i.val < 56 then
              22
            else
              24
          else
            if i.val < 58 then
              6
            else
              7

def nextLow (i : Fin 25) : Fin 25 :=
  if i.val < 12 then
    if i.val < 6 then
      if i.val < 3 then
        if i.val < 1 then
          0
        else
          if i.val < 2 then
            2
          else
            4
      else
        if i.val < 4 then
          5
        else
          if i.val < 5 then
            6
          else
            8
    else
      if i.val < 9 then
        if i.val < 7 then
          10
        else
          if i.val < 8 then
            5
          else
            11
      else
        if i.val < 10 then
          8
        else
          if i.val < 11 then
            6
          else
            11
  else
    if i.val < 18 then
      if i.val < 15 then
        if i.val < 13 then
          14
        else
          if i.val < 14 then
            15
          else
            17
      else
        if i.val < 16 then
          17
        else
          if i.val < 17 then
            18
          else
            19
    else
      if i.val < 21 then
        if i.val < 19 then
          20
        else
          if i.val < 20 then
            10
          else
            21
      else
        if i.val < 23 then
          if i.val < 22 then
            0
          else
            23
        else
          if i.val < 24 then
            24
          else
            6

def nextHigh (i : Fin 25) : Fin 25 :=
  if i.val < 12 then
    if i.val < 6 then
      if i.val < 3 then
        if i.val < 1 then
          1
        else
          if i.val < 2 then
            3
          else
            4
      else
        if i.val < 4 then
          5
        else
          if i.val < 5 then
            7
          else
            9
    else
      if i.val < 9 then
        if i.val < 7 then
          10
        else
          if i.val < 8 then
            5
          else
            12
      else
        if i.val < 10 then
          9
        else
          if i.val < 11 then
            6
          else
            13
  else
    if i.val < 18 then
      if i.val < 15 then
        if i.val < 13 then
          14
        else
          if i.val < 14 then
            16
          else
            10
      else
        if i.val < 16 then
          17
        else
          if i.val < 17 then
            18
          else
            16
    else
      if i.val < 21 then
        if i.val < 19 then
          18
        else
          if i.val < 20 then
            10
          else
            22
      else
        if i.val < 23 then
          if i.val < 22 then
            1
          else
            23
        else
          if i.val < 24 then
            10
          else
            7

def rep (i : Fin 25) : Fin 59 :=
  if i.val < 12 then
    if i.val < 6 then
      if i.val < 3 then
        if i.val < 1 then
          0
        else
          if i.val < 2 then
            1
          else
            2
      else
        if i.val < 4 then
          3
        else
          if i.val < 5 then
            4
          else
            6
    else
      if i.val < 9 then
        if i.val < 7 then
          8
        else
          if i.val < 8 then
            9
          else
            12
      else
        if i.val < 10 then
          13
        else
          if i.val < 11 then
            16
          else
            17
  else
    if i.val < 18 then
      if i.val < 15 then
        if i.val < 13 then
          18
        else
          if i.val < 14 then
            23
          else
            24
      else
        if i.val < 16 then
          30
        else
          if i.val < 17 then
            31
          else
            32
    else
      if i.val < 21 then
        if i.val < 19 then
          35
        else
          if i.val < 20 then
            37
          else
            43
      else
        if i.val < 23 then
          if i.val < 22 then
            47
          else
            48
        else
          if i.val < 24 then
            52
          else
            56

def bits (i : Fin 59) : Gates := fun j => (mask i).testBit j.val

def nextState (i : Fin 59) (b : Bool) : Fin 59 := if b then high i else low i

def advance (i : Fin 25) (b : Bool) : Fin 25 := if b then nextHigh i else nextLow i

def showPair (i : Fin 25) : Bool × Bool := outputs (bits (rep i))

def code (u : List Bool) : Fin 25 := u.foldl advance (tag 0)

def decode (i : Fin 25) (v : List Bool) : Bool × Bool := showPair (v.foldl advance i)

end Seeker.Origin188.InputOnly
