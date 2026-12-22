/-
name: APFSib_BranchesOfMergedRunsEventsOfBranchesKeptApartTheirMapsAndWhatTheyReturnInWholeBills
title: Branches of merged runs, events of branches kept apart, their maps, and what they return in whole bills
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K5 on the rebuilt occupant, Closet 092e29669, 22 December 2026, on the author's word to him of 14:51, "Yes, let's close K5 next.";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Branch: closed runs merged with no record of which. Event: branches kept apart. actOf, backOf: an event's map and its effect, measured against N
    branches of L runs that do nothing. besideReference: the event done on the member at every ring of the reference.
 2. ownScore, returnedBy: what a branch's ends pay, and an event's share.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFSib_AMapOfAMemberExtendedBesideAReferenceItsCornerMatrixAndWhatItIsToBePositiveBesideEveryReference
import Theorems.Thm_APFSib_one_reference_of_the_members_own_size_decides_whether_a_map_is_positive_beside_every_reference_and_the_mirror_passes_alone_and_fails_beside_one

set_option autoImplicit false

namespace APFSib.K5OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant

open scoped TensorProduct ComplexOrder

variable {k n : ℕ}

/-- A branch: closed runs merged, with no record of which was run. -/
abbrev Branch (n : ℕ) := List (List (RMove n))

/-- An event: branches kept apart, a record saying which. -/
abbrev Event (n : ℕ) := List (Branch n)

/-- **The map of an event,** measured against `N` branches of `L` runs that do nothing. -/
noncomputable def actOf (N L : ℕ) (E : Event n) : Maps n := ((1 / (N * L ^ 2) : ℝ) : ℂ) • (E.map fun S => conjBy (runNum S)).sum

/-- The effect of an event: what it makes of the unit, read back. -/
noncomputable def backOf (N L : ℕ) (E : Event n) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 / (N * L ^ 2) : ℝ) : ℂ) • (E.map fun S => (runNum S)ᴴ * runNum S).sum

/-- The event done on the member, at every ring of the reference. -/
def besideReference (k : ℕ) (E : Event n) : Event (k * n) := E.map fun S => S.map (secondRun k)

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- What a branch's ends pay, closed on themselves: the completed score of the ends with the branch run on `P`. -/
noncomputable def ownScore (S : Branch n) (P : List (Outs n)) : ℝ := runScore eps T (endsAfter S P) S P

/-- **What an event returns:** what its branches' ends pay, over what the `N` branches of `L` runs that do nothing pay. -/
noncomputable def returnedBy (N L : ℕ) (E : Event n) (P : List (Outs n)) : ℝ :=
  (E.map fun S => ownScore eps T S P).sum / (N * ownScore eps T (reference n L) P)

end APFSib.K5OnTheOccupant
