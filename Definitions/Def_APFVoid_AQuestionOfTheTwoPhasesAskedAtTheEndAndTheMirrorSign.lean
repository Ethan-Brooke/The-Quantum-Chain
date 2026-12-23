/-
name: APFVoid_AQuestionOfTheTwoPhasesAskedAtTheEndAndTheMirrorSign
title: A question of the two phases asked at the end and the mirror sign
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: fromGates, phases, read, askFor, offered, mirror. The question is fixed before the preparation.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoOriginalKnocksOneAfterTheOtherAndWhatTheyDoToTwoHeldBanks
import Theorems.Thm_APFVoid_On_096_neither_of_the_two_banks_can_be_moved_by_both_of_the_later_single_knocks_whatever_word_was_run_before_and_any_run_of_double_knocks_can_be_cleared_with_no_meeting

set_option autoImplicit false

noncomputable section

namespace Astra.ReadTurn096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Interface149 (eight)

open TwoInputs096 (Phase Pair lamp)

open EmissionMultiplicity (source W)

open NativeGuard096 (Data data ask law fee)

open Banks096 (held bank trial onBoth)

def fromGates (a b : Bool) : Phase :=
  if a then (if b then 1 else 0) else if b then 2 else 3

def phases (d : Data) : Pair := (fromGates (d 4) (d 8),fromGates (d 13) (d 17))

def read (s : Room) := phases (data s)

/-- Test fixed before the preparation. It is an optional later question. -/
def askFor (f : Pair → Bool) (b : Bool) : W := ask (fun d => f (phases d)==b) id

def offered (p : Pair) (n : ℕ) (f : Pair → Bool) (b : Bool) :=
  (trial p n).append (askFor f b)

def mirror (p : Pair) := lamp (p.1,-p.2)

end Astra.ReadTurn096
