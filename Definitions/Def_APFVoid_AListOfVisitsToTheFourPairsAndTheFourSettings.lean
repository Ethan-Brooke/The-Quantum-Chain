/-
name: APFVoid_AListOfVisitsToTheFourPairsAndTheFourSettings
title: A list of visits to the four pairs and the four settings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Site, Trace, Prepare, slots, shot, reverseAt, mark, a, b, c, d, passes, allOnce. Two members on each side.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AQuestionOfTheTwoPhasesAskedAtTheEndAndTheMirrorSign
import Theorems.Thm_APFVoid_On_two_held_banks_the_usual_sign_changes_at_every_common_knock_and_the_mirror_never_does_and_a_sign_that_must_change_at_each_is_one_that_either_single_knock_changes_alike

set_option autoImplicit false

noncomputable section

namespace Astra.FourChecks096

open APFPaper1.Continuation APFOne

open TwoInputs096 (Phase Pair answer)

open JointFlight096 (Slot route)

open JointReading096 (measured unit)

open EmissionMultiplicity (source)

open Banks096 (onBoth)

abbrev Site := Bool × Bool

abbrev Trace := List Site

abbrev Prepare := Site → Pair

def slots (t : Trace) (p : Prepare) : List Slot := t.map fun i => some (p i)

def shot (C : NNReal) (t : Trace) (p : Prepare) := measured C (slots t p)

def reverseAt (m : Site) (i : Site) : Pair :=
  (if m.1 && i.1 then 2 else 0, if m.2 && i.2 then 2 else 0)

def mark (C : NNReal) (t : Trace) (m : Site) := shot C t (reverseAt m)

def a : Site := (false,false)

def b : Site := (false,true)

def c : Site := (true,false)

def d : Site := (true,true)

def passes (C : NNReal) (t : Trace) :=
  mark C t a=4 ∧ mark C t b=0 ∧ mark C t c=0 ∧ mark C t d=0

def allOnce (t : Trace) := ∀ i : Site, t.count i=1

variable (C : NNReal) (ok : 4≤cap C gTwo)

include ok

end Astra.FourChecks096
