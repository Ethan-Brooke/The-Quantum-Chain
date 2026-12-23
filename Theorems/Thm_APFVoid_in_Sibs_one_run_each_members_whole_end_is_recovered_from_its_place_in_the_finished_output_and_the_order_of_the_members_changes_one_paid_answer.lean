/-
name: APFVoid_in_Sibs_one_run_each_members_whole_end_is_recovered_from_its_place_in_the_finished_output_and_the_order_of_the_members_changes_one_paid_answer
title: In Sib's one run each member's whole end is recovered from its place in the finished output, and the order of the members changes one paid answer
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the Paper 5 merge and paid rereads, Closet void/paper5-merge-rereads, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. recover: a decoder that uses position alone gives every member's own end, in the order the members were drawn.
 2. paidPermutation: two orders of the same three members, at one width with one book, differ in one paid answer.
note: So the bill of the merged run can serve K1 while the raw rings still keep which member was which, in the sense of record 154. The general input of oriented multiplicity is not derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheEndOfEachMemberReadByItsPlaceInTheFinishedOutput
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_every_merged_score_is_one_run_with_one_bill_when_the_members_are_held_side_by_side_on_rings_of_their_own
import Definitions.Def_APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll

set_option autoImplicit false

namespace Astra.OriginalMergeScope

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.K1OnNRings APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K2OneRun APFSib.K1Experiments

theorem recover {n : ℕ} (L : Members n) :
    blocks n L.length (doneTo (allRuns L) (start L)) =
      L.map (fun b => doneTo b.1 b.2) := by
  rw [the_members_run_side_by_side]
  induction L with
  | nil => rfl
  | cons a L ih =>
    simpa [blocks,finish,beside] using congrArg (List.cons (doneTo a.1 a.2)) ih

/-- Merely permuting the same three members changes one native terminal answer.
This is a comparison in the same width, with the same empty book and charge. -/
theorem paidPermutation (m : Made) (eps : NNReal) (C : ℕ → NNReal) (fits : eps ≤ C 3) :
    ∀ b : Bool, ∃ x : StM m 3,
      x.2 = ∅ ∧ readAgainst (m.outs 3 x.1) = (if b then finish (offers true) else finish (offers false)) ∧
      (CtM m eps C 3 x ⟨3,Word.single (.draw ((0 : Fin 3),false))⟩ ↔ b = false) := by
  intro b
  let o : Outs 3 := if b then finish (offers true) else finish (offers false)
  obtain ⟨v,hv⟩ := m.every 3 (place o)
  have outs : readAgainst (m.outs 3 v) = o := by rw [hv,every_combination_is_held]
  let i : Rd 3 := (0,false)
  have bit : o i = !b := by cases b <;> decide
  refine ⟨(v,∅),rfl,outs,?_⟩
  constructor
  · rintro ⟨⟨_,_,⟨_,hit⟩,_⟩,_⟩
    change readAgainst (m.outs 3 v) i = true at hit
    rw [outs,bit] at hit
    cases b <;> simp_all
  · rintro rfl
    have hit : readAgainst (m.outs 3 v) i = true := by rw [outs,bit]; rfl
    refine ⟨⟨_,_,⟨rfl,hit⟩,rfl⟩,?_⟩
    change eps * ((({recOf i} ∪ ∅ : Finset (ℕ × Bool)).card : ℕ) : NNReal) ≤ C 3
    simpa using fits

end Astra.OriginalMergeScope
