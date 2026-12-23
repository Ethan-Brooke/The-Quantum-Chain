/-
name: APFAuditor_one_vector_goes_by_one_asking_on_the_same_rings_to_any_list_of_vectors_whose_sizes_add_to_its_own
title: One vector goes, by one asking on the same rings, to any list of vectors whose sizes add to its own
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 296, on Sib 665 and builder 631 and 632, Closet 80f74fdf8, auditor/296/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 slice: for a vector and a list of vectors with rational entries whose sizes add to its size, there are rational maps, one to each, whose squares add to one, and which take the vector to each of them.
note: Found by the Auditor before she read the builder's `spread` (row 4434), and by the same turn of one long vector. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_five_lines_on_how_often_an_answer_comes_each_set_beside_an_installed_sentence_give_the_trace_rule_where_two_idle_members_can_be_held_beside
import Definitions.Def_APFSib_FiveLinesOnHowOftenAnAnswerComesFourOfOneTrialAndOneThatSetsTwoTrialsSideBySide

set_option autoImplicit false

namespace APFAuditor.Fixed296

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

open APFSib.ClosingOnTheOccupant

open scoped Topology

variable {k j n : ℕ}

/-- The large array only indexes the rows of a stack of maps. The instrument
has n input and n output coordinates throughout. -/
theorem slice (z : Fin j) (w : Fin n → ℂ) (v : Fin j → Fin n → ℂ)
    (len : star w ⬝ᵥ w = ∑ x, star (v x) ⬝ᵥ v x)
    (rw' : ∀ i, w i ∈ ratParts) (rv : ∀ x i, v x i ∈ ratParts) :
    ∃ K : Fin j → Matrix (Fin n) (Fin n) ℂ, (∀ x, Rational (K x)) ∧
      (∑ x, (K x)ᴴ * K x) = 1 ∧ ∀ x, K x *ᵥ w = v x := by
  classical
  let t : Fin j × Fin n ≃ Fin (j*n) := finProdFinEquiv
  let A : Fin (j*n) → ℂ := fun i => if (t.symm i).1 = z then w (t.symm i).2 else 0
  let B : Fin (j*n) → ℂ := fun i => v (t.symm i).1 (t.symm i).2
  have l : star A ⬝ᵥ A = star B ⬝ᵥ B := by
    simp only [dotProduct, Pi.star_apply, ← Equiv.sum_comp t, Fintype.sum_prod_type,
      A,B,Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single z]
    · simpa [dotProduct] using len
    · intro x _ h
      simp [h]
    · simp
  have r : ∀ i, A i ∈ ratParts := by
    intro i
    dsimp only [A]
    split_ifs
    · exact rw' _
    · exact ratParts.zero_mem
  obtain ⟨Un,hU,u,_,rU⟩ := carried_across A B 0 l (by simp) r (fun _ => rv _ _)
  let K : Fin j → Matrix (Fin n) (Fin n) ℂ := fun x => Matrix.of fun i b => Un (t (x,i)) (t (z,b))
  refine ⟨K,fun _ _ _ => rU _ _,?_,?_⟩
  · ext a b
    have q := congrArg (fun D : Matrix (Fin (j*n)) (Fin (j*n)) ℂ => D (t (z,a)) (t (z,b))) hU
    simp only [mul_apply, ← Equiv.sum_comp t, Fintype.sum_prod_type, conjTranspose_apply,
      one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and] at q
    simpa [K, Matrix.sum_apply, mul_apply, one_apply, t.injective.eq_iff] using q
  · intro x
    funext i
    have q := congrFun u (t (x,i))
    rw [mulVec,dotProduct,← Equiv.sum_comp t,Fintype.sum_prod_type,Finset.sum_eq_single z] at q
    · simpa [K,mulVec,dotProduct,A,B] using q
    · intro y _ hy
      simp [A,hy]
    · simp

end APFAuditor.Fixed296
