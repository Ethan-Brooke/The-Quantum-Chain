/-
name: APFBuilder_HowManyRingsEachRegionOfTheLineHasWhereEachLoopsMembersHaveTheirsAndWhenARunGoesFreely
title: How many rings each region of the line has, where each loop's members have theirs, and when a run goes freely
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Coherent623 and Growing623, 22 December 2026, on the Auditor's message 287 to this seat; research, carried under record 196.
 Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 1. lineSize: rings for each member of the k-th loop, and beside them the whole region before.
 2. ringsAt: where the members of the k-th loop have their rings in the k-th region: the new ones.
 3. GoesFree: a run goes from one state to another, is allowed, keeps no record and costs nothing.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheOutputsOfASmallerRegionAmongThoseOfALargerAndWhereEachMemberOfAFamilyHasItsRings
import Definitions.Def_APFBuilder_TheRingsOfThreePartsCountedInEitherOrder
import Theorems.Thm_APFBuilder_a_larger_region_of_held_rings_holds_a_smaller_one_whole_and_every_large_enough_region_turns_one_ring_by_one_closed_run_as_near_as_is_asked
import Theorems.Thm_APFBuilder_going_into_a_larger_region_by_way_of_a_middle_one_is_going_in_directly_for_what_is_read_what_is_drawn_and_what_is_done

set_option autoImplicit false

namespace APFBuilder.Regions623

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant Filter

variable {n : ℕ}

/-- How many rings the `k`th region of the line has: rings for each member of the `k`th loop, and beside them the whole region before. -/
def lineSize (S : ℕ → List (List (RMove n))) : ℕ → ℕ
  | 0 => rings n (S 0).length
  | k + 1 => rings n (S (k + 1)).length + lineSize S k

/-- Where the members of the `k`th loop have their rings in the `k`th region: the new ones. -/
def ringsAt (S : ℕ → List (List (RMove n))) : (k : ℕ) → Fin (S k).length × Fin n → Fin (lineSize S k)
  | 0 => fun a => ringsOf n (S 0).length a.1 a.2
  | k + 1 => fun a => Fin.castAdd (lineSize S k) (ringsOf n (S (k + 1)).length a.1 a.2)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal)

/-- A run of a region goes from one state to another freely: it is allowed, it keeps no record and it costs nothing. -/
def GoesFree {G : ℕ} (W : List (RMove G)) (x y : StM m G) : Prop :=
  y.2 = ∅ ∧ Executes (stepM m) (after (holdsOf W) (Word.nil G)) x y ∧ CtM m e C G x ⟨G, after (holdsOf W) (Word.nil G)⟩ ∧
    calibration e G (resource G ⟨G, after (holdsOf W) (Word.nil G)⟩) = 0

end APFBuilder.Regions623
