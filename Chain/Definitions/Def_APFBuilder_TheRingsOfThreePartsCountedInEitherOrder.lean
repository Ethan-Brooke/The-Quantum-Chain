/-
name: APFBuilder_TheRingsOfThreePartsCountedInEitherOrder
title: The rings of three parts, counted in either order
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Coherent623 and Growing623, 22 December 2026, on the Auditor's message 287 to this seat; research, carried under record 196.
 Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 sameRings: the outputs of a region of c + b + a rings, matched with those of c + (b + a).
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheOutputsOfASmallerRegionAmongThoseOfALargerAndWhereEachMemberOfAFamilyHasItsRings
import Theorems.Thm_APFBuilder_a_larger_region_of_held_rings_holds_a_smaller_one_whole_and_every_large_enough_region_turns_one_ring_by_one_closed_run_as_near_as_is_asked

set_option autoImplicit false

namespace APFBuilder.Regions623

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant

/-- The rings of a region of `c + b + a`, counted as those of `c + (b + a)`. -/
def sameRings (c b a : ℕ) : Rd (c + b + a) ≃ Rd (c + (b + a)) :=
  Equiv.prodCongr (finCongr (Nat.add_assoc c b a)) (Equiv.refl Bool)

variable {a : ℕ} (b c : ℕ)

end APFBuilder.Regions623
