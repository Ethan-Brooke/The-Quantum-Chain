/-
name: APFVoid_TheThirtyTwoKnocksTheSixReadingsAndHowManyCross
title: The thirty-two knocks, the six readings, and how many cross
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 Trial, signList, trials: a setting and which member is knocked, and the list of all. flips, count: whether a yes or no crosses, and how often. vertex, representatives: the six exchange-blind readings.
 five, edge, changes: the five named knocks and the readings before and after. rival: the control.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheDiagonalBitAFixedScreenAndABitHeldOnTheRoomWithTheBookingAsItsOneRecord
import Definitions.Def_APFVoid_WhichOfTheTwoAxesHasTheLitHeading
import Theorems.Thm_APFVoid_two_controls_a_bit_held_along_two_knocks_and_a_bit_held_from_one_start_along_one_tell_the_middle_histories_apart_on_the_original_trial
import Theorems.Thm_APFVoid_the_only_yes_or_no_of_the_exchange_blind_delivery_that_crosses_on_one_knock_at_every_start_is_which_axis_is_lit_one_way_or_the_other

set_option autoImplicit false

namespace Astra.Interactions316

open Astra.CommonRead316 Astra.HeldCross316

open Astra.ExchangeMates316 (leftSign rightSign)

open Seeker.Keep233 (Signs)

abbrev Trial := Setting × Bool

def signList : List Signs := [(false,false),(false,true),(true,false),(true,true)]

def trials : List Trial := do
  let a ← signList
  let b ← signList
  let i ← [false,true]
  return ((a,b),i)

def flips (F : Setting → Bool) (t : Trial) := F t.1 != F (move t.2 t.1)

def count (F : Setting → Bool) := (trials.filter (flips F)).length

def vertex (a : Setting) : Fin 6 :=
  if lamp a = lamp (leftSign,rightSign) then 0 else
  if lamp a = lamp (move false east) then 1 else
  if lamp a = lamp west then (if HeldControl316.diagonal a then 2 else 3) else
    (if HeldControl316.diagonal a then 4 else 5)

def representatives : Fin 6 → Setting :=
  ![(leftSign,rightSign),move false east,west,east,(rightSign,rightSign),(leftSign,(false,false))]

/-- Five separately launched comparisons, each knocking the first member. -/
def five : List Trial := [(west,false),(east,false),((rightSign,rightSign),false),
  ((leftSign,(false,false)),false),((leftSign,rightSign),false)]

def edge (t : Trial) := (vertex t.1,vertex (move t.2 t.1))

def changes (f : Fin 6 → Bool) (v : Fin 6 × Fin 6) := f v.1 != f v.2

/-- A fixed present-value screen that agrees with the alternating coloring
    except at the delivered reading of the exchanged midpoint. -/
def rival (a : Setting) := decide (vertex a ≥ 3)

end Astra.Interactions316
