/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_TheTwentyFiveInputOnlyWitnesses
title: Twenty-five input-only preparations and finite tests using both signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Representatives from the low and high transitions on the designated initial ring.
statement: Supply words and a decision tree to test whether the twenty-five-label upper bound is attained. Each question asks for one output after an alternative suffix.
-/
import Definitions.Def_APFSeeker_TheInputOnlyRingTable

set_option autoImplicit false

namespace Seeker.Origin188.InputOnly

def witness (i : Fin 25) : List Bool :=
  if i.val < 12 then
    if i.val < 6 then
      if i.val < 3 then
        if i.val < 1 then
          []
        else
          if i.val < 2 then
            [true]
          else
            [true, false]
      else
        if i.val < 4 then
          [true, true]
        else
          if i.val < 5 then
            [true, false, false]
          else
            [true, true, false]
    else
      if i.val < 9 then
        if i.val < 7 then
          [true, false, false, false]
        else
          if i.val < 8 then
            [true, false, false, true]
          else
            [true, true, false, false]
      else
        if i.val < 10 then
          [true, true, false, true]
        else
          if i.val < 11 then
            [true, false, false, false, false]
          else
            [true, true, false, false, false]
  else
    if i.val < 18 then
      if i.val < 15 then
        if i.val < 13 then
          [true, true, false, false, true]
        else
          if i.val < 14 then
            [true, true, false, false, false, true]
          else
            [true, true, false, false, true, false]
      else
        if i.val < 16 then
          [true, true, false, false, false, true, false]
        else
          if i.val < 17 then
            [true, true, false, false, false, true, true]
          else
            [true, true, false, false, true, false, false]
    else
      if i.val < 21 then
        if i.val < 19 then
          [true, true, false, false, false, true, true, false]
        else
          if i.val < 20 then
            [true, true, false, false, true, false, false, false]
          else
            [true, true, false, false, false, true, true, false, false]
      else
        if i.val < 23 then
          if i.val < 22 then
            [true, true, false, false, false, true, true, false, false, false]
          else
            [true, true, false, false, false, true, true, false, false, true]
        else
          if i.val < 24 then
            [true, true, false, false, false, true, true, false, false, true, false]
          else
            [true, true, false, false, false, true, true, false, false, true, false, false]

def identify (f : List Bool → Bool × Bool) : ℕ :=
  if (f []).1 then
    if (f [true, false, false]).2 then
      if (f [false]).2 then
        if (f []).2 then
          9
        else
          if (f [false, false]).2 then
            5
          else
            4
      else
        if (f []).2 then
          7
        else
          if (f [false, false]).2 then
            3
          else
            1
    else
      if (f []).2 then
        if (f [false]).2 then
          8
        else
          if (f [false, false]).1 then
            6
          else
            14
      else
        if (f [false]).1 then
          if (f [false, false]).2 then
            2
          else
            0
        else
          23
  else
    if (f []).2 then
      if (f [false]).2 then
        if (f [false]).1 then
          12
        else
          if (f [false, false]).2 then
            11
          else
            13
      else
        if (f [false, false]).1 then
          19
        else
          if (f [false, false]).2 then
            15
          else
            16
    else
      if (f [false]).1 then
        if (f [false]).2 then
          if (f [true, false]).1 then
            24
          else
            10
        else
          if (f [false, false]).1 then
            21
          else
            22
      else
        if (f [false]).2 then
          17
        else
          if (f [false, false]).1 then
            20
          else
            18

end Seeker.Origin188.InputOnly
