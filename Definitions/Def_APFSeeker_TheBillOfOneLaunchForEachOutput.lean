/-
name: APFSeeker_TheBillOfOneLaunchForEachOutput
title: The bill of one launch for each output
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: fired, bill, gross, excess. And what is over the base.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_duplication_at_both_arbitrary_ends_follows_from_the_closure_of_attained_comparisons
import Definitions.Def_APFSeeker_TwoPresentSignsAndTheTwoQuestionsOfThem
import Theorems.Thm_APFSeeker_On_two_present_signs_a_making_at_home_runs_at_six_units_exactly_when_they_agree_and_the_reread_of_one_port_at_five_units_exactly_when_they_are_opposed

set_option autoImplicit false

noncomputable section

namespace Seeker.Link371

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370

open APFOne (gTwo InClass cap)

open APFOne.OccupiedFlight (charge)

open Astra.EmissionMultiplicity (source)

open scoped Classical

/-- A statistic of the two offered continuations, with no controller in the word. -/
def fired (C : NNReal) (x y : Bool) : Bool :=
  if InClass C gTwo source ⟨_,test x y true⟩ then true else false

def bill (C : NNReal) (x y : Bool) : ℕ :=
  (charge (test x y (fired C x y))).card

variable (C : NNReal) (hc : 1 ≤ C) (hr : APFOne.Respects C) (ok : 6 ≤ cap C gTwo)

variable {n : ℕ}

/-- One fresh launch per output, counting each full original word. -/
def gross (p : Outs n) (w : List (RMove n)) (e : Outs n) : ℕ :=
  ∑ i : Rd n, bill C (doneTo (holdsOf w) p i) (e i)

/-- The five addresses already spent per comparison remain in gross. -/
def excess (δ : NNReal) (p : Outs n) (w : List (RMove n)) (e : Outs n) : ℝ :=
  (δ : ℝ) * ((gross C p w e : ℝ) - 10*n)

variable (m : Made) (δ : NNReal) (K : ℕ → NNReal)

variable (hK : ∀ g, δ * (2 * g : ℕ) ≤ K g)

end Seeker.Link371
