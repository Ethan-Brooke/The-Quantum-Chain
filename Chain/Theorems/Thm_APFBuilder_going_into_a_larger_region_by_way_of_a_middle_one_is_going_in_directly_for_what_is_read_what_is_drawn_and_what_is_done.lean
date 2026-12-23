/-
name: APFBuilder_going_into_a_larger_region_by_way_of_a_middle_one_is_going_in_directly_for_what_is_read_what_is_drawn_and_what_is_done
title: Going into a larger region by way of a middle one is going in directly, for what is read, what is drawn and what is done
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Coherent623 and Growing623, 22 December 2026, on the Auditor's message 287 to this seat; research, carried under record 196.
 Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 Three regions of held rings, each holding the one before it whole (row 4220).
 1. named_by_the_middle_is_named_directly: an output of the smallest, named in the middle and then in the largest, is the output named there directly.
 2. drawn_by_the_middle_is_drawn_directly: so what is drawn there is the same.
 3. done_by_the_middle_is_done_directly: and the smallest region's holds, carried in by the middle one, do to every reading of the largest what they do
    when carried in directly.
note: The two counts of the rings, c + (b + a) and (c + b) + a, are matched by sameRings. K3 is not marked discharged by this row. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheRingsOfThreePartsCountedInEitherOrder
import Theorems.Thm_APFBuilder_a_larger_region_of_held_rings_holds_a_smaller_one_whole_and_every_large_enough_region_turns_one_ring_by_one_closed_run_as_near_as_is_asked
import Definitions.Def_APFBuilder_TheOutputsOfASmallerRegionAmongThoseOfALargerAndWhereEachMemberOfAFamilyHasItsRings

set_option autoImplicit false

namespace APFBuilder.Regions623

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant

variable {a : ℕ} (b c : ℕ)

/-- **An output keeps its place.** Named in the middle region and then in the largest, it is the output named there directly. -/
theorem named_by_the_middle_is_named_directly (i : Rd a) : inLarger c (inLarger b i) = sameRings c b a (inLarger (c + b) i) := by
  obtain ⟨r, y⟩ := i
  refine Prod.ext (Fin.ext ?_) rfl
  show c + (b + (r : ℕ)) = c + b + (r : ℕ)
  omega

theorem drawn_by_the_middle_is_drawn_directly (D : Finset (Rd a)) :
    (D.map (inLarger b)).map (inLarger c) = (D.map (inLarger (c + b))).map (sameRings c b a).toEmbedding := by
  rw [Finset.map_map, Finset.map_map]
  congr 1; ext1 i
  exact named_by_the_middle_is_named_directly b c i

/-- **And what is done there is the same.** The smaller region's holds, carried into the middle region and then into the largest, do to
every reading of the largest what they do when carried there directly. -/
theorem done_by_the_middle_is_done_directly (l : List (Hold a)) (q : Outs (c + (b + a))) (x : Rd (c + b + a)) :
    doneTo ((l.map (right b)).map (right c)) q (sameRings c b a x) =
      doneTo (l.map (right (c + b))) (fun y => q (sameRings c b a y)) x := by
  have e1 : doneTo ((l.map (right b)).map (right c)) q = beside (fun x : Rd c => q (Fin.castAdd _ x.1, x.2))
      (beside (fun x : Rd b => q (Fin.natAdd c (Fin.castAdd a x.1), x.2)) (doneTo l fun x : Rd a => q (Fin.natAdd c (Fin.natAdd b x.1), x.2))) := by
    conv_lhs => rw [two_parts q, right_run]
    congr 1
    conv_lhs => rw [two_parts (fun x : Rd (b + a) => q (Fin.natAdd c x.1, x.2)), right_run]
  have e2 : doneTo (l.map (right (c + b))) (fun y => q (sameRings c b a y)) =
      beside (fun x : Rd (c + b) => q (sameRings c b a (Fin.castAdd a x.1, x.2)))
        (doneTo l fun x : Rd a => q (sameRings c b a (Fin.natAdd (c + b) x.1, x.2))) := by
    conv_lhs => rw [two_parts (fun y => q (sameRings c b a y)), right_run]
  have e3 : (fun x : Rd a => q (sameRings c b a (Fin.natAdd (c + b) x.1, x.2))) = fun x : Rd a => q (Fin.natAdd c (Fin.natAdd b x.1), x.2) := by
    funext x; exact congrArg q (named_by_the_middle_is_named_directly b c x).symm
  rw [e1, e2, e3]
  obtain ⟨s, y⟩ := x
  induction s using Fin.addCases with
  | left s =>
      rw [new_part]
      induction s using Fin.addCases with
      | left i =>
          have h : sameRings c b a (Fin.castAdd a (Fin.castAdd b i), y) = (Fin.castAdd (b + a) i, y) := Prod.ext (Fin.ext rfl) rfl
          rw [h, new_part]
      | right j =>
          have h : sameRings c b a (Fin.castAdd a (Fin.natAdd c j), y) = (Fin.natAdd c (Fin.castAdd a j), y) := Prod.ext (Fin.ext rfl) rfl
          rw [h]
          exact (congrFun (old_part _ _) (Fin.castAdd a j, y)).trans (new_part _ _ j y)
  | right r =>
      have h : sameRings c b a (Fin.natAdd (c + b) r, y) = (Fin.natAdd c (Fin.natAdd b r), y) := (named_by_the_middle_is_named_directly b c (r, y)).symm
      rw [h]
      exact ((congrFun (old_part _ _) (Fin.natAdd b r, y)).trans (congrFun (old_part _ _) (r, y))).trans
        (congrFun (old_part (fun x : Rd (c + b) => q (sameRings c b a (Fin.castAdd a x.1, x.2))) _) (r, y)).symm

end APFBuilder.Regions623
