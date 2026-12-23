/-
name: APFSib_any_state_of_the_fragment_is_made_afresh_from_any_other_by_one_change_of_the_fragment
title: Any state of the fragment is made afresh from any other by one change of the fragment
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, equal shares and equal chances, Closet b9420d2c0 and a0afe6743, 22 December 2026, on the author's words to him of 16:35, "So one sentence left to born?",
 and 16:45, "There is a proof for this - check math lit."; research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 made_afresh: for each state there is one change that gives a state of the same matrix, from every state it is given.
note: The same matrix is meant, and not the same history. The change keeps separate branches. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFSib_the_closing_theorem_whole_the_six_items_the_measurements_asked_exactly_the_only_numbers_that_meet_the_four_conditions_and_how_often_in_shares
import Theorems.Thm_APFSib_on_any_state_numbers_that_sum_to_one_over_questions_asked_together_and_are_equal_where_the_shares_are_equal_are_the_shares_of_whole_bills
import Theorems.Thm_APFSib_a_branchs_ends_pay_nothing_or_at_least_one_whole_epsilon

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

/-- The whole size of a state is a whole number. -/
theorem a_states_size_is_whole (F : List (List (Outs n))) : ∃ t : ℕ, (outerOf F).trace = (t : ℂ) := by
  induction F with
  | nil => exact ⟨0, by simp [outerOf]⟩
  | cons P F ih =>
      obtain ⟨t, ht⟩ := ih
      choose g hg using a_familys_number_is_whole P
      have nn : 0 ≤ ∑ i, (g i).norm := Finset.sum_nonneg fun i _ => GaussianInt.norm_nonneg _
      obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le nn
      refine ⟨s + t, ?_⟩
      rw [outerOf_cons, trace_add, ht, trace_vecMulVec, dotProduct, Nat.cast_add]
      congr 1
      have : ((∑ i, (g i).norm : ℤ) : ℂ) = (s : ℂ) := by rw [hs]; simp
      rw [← this]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg i, Pi.star_apply, hg i, Complex.star_def, Complex.mul_conj]
      rw [← GaussianInt.intCast_real_norm]; push_cast; rfl

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include heps hT in
/-- **23. Any state is made afresh from any other,** by one change of the fragment. -/
theorem made_afresh (F : Kept n) : ∃ p : Change eps T, ∀ G : Kept n, rho (endsKept p.E G.1) = rho F.1 := by
  classical
  obtain ⟨t, ht⟩ := a_states_size_is_whole F.1
  have tr : (outerOf F.1).trace.re = t := by rw [ht]; simp
  have t1 : 1 ≤ t := by have := outerOf_big F.2; rw [tr] at this; exact_mod_cast this
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  -- one branch for each family and each ring: read the ring, and make the family
  have one : ∀ (P : List (Outs n)) (j : Fin n), ∃ S : Branch n, runNum S = (2 : ℂ) • vecMulVec (famNum P) (Pi.single j 1) := fun P j => by
    choose g hg using a_familys_number_is_whole P
    obtain ⟨S, hS⟩ := every_doubled_map_is_a_familys (vecMulVec g (Pi.single j 1))
    refine ⟨S, ?_⟩
    rw [hS, two_smul ℤ, two_smul ℂ]
    have : (vecMulVec g (Pi.single j 1)).map GaussianInt.toComplex = vecMulVec (famNum P) (Pi.single j 1) := by
      ext a b; rw [Matrix.map_apply, vecMulVec_apply, vecMulVec_apply, map_mul, ← hg]
      congr 1; by_cases h : b = j
      · subst h; simp
      · simp [h]
    rw [this]
  choose B hB using one
  let E : Event n := F.1.flatMap fun P => (List.finRange n).map (B P)
  have act : ∀ X : Matrix (Fin n) (Fin n) ℂ, actOf t 2 E X = X.trace • rho F.1 := fun X => by
    have row : ∀ P : List (Outs n), (((List.finRange n).map (B P)).map fun S => runNum S * X * (runNum S)ᴴ).sum =
        (4 * X.trace) • vecMulVec (famNum P) (star (famNum P)) := fun P => by
      rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn, trace, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.comp, hB]
      rw [conjTranspose_smul, conjTranspose_vecMulVec, smul_mul_assoc, smul_mul_smul_comm, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
      congr 1
      simp; left; norm_num
    have all : (E.map fun S => runNum S * X * (runNum S)ᴴ).sum = (4 * X.trace) • outerOf F.1 := by
      have : ∀ F : List (List (Outs n)), ((F.flatMap fun P => (List.finRange n).map (B P)).map fun S => runNum S * X * (runNum S)ᴴ).sum = (4 * X.trace) • outerOf F := fun F => by
        induction F with
        | nil => simp [outerOf]
        | cons P F ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, row, outerOf_cons, smul_add]
      exact this F.1
    rw [actOf_apply, all, rho, tr, smul_smul, smul_smul]
    congr 1; push_cast; field_simp; norm_num
  have back : backOf t 2 E = 1 := by
    refine (the_bills_keep_the_account eps heps T hT t 2 t1 (by norm_num) E).2.2.2.2 fun Z => ?_
    rw [act, trace_smul, rho_trace F, smul_eq_mul, mul_one]
  refine ⟨⟨t, 2, E, t1, by norm_num, (the_bills_say eps heps T hT t 2 t1 (by norm_num) E).2.2 back⟩, fun G => ?_⟩
  show rho (endsKept E G.1) = rho F.1
  rw [(a_change_carries_states_on t 2 t1 (by norm_num) E back G).2, act, rho_trace G, one_smul]

include heps hT in
theorem kept_after (p : Change eps T) (F : Kept n) : ∃ P ∈ endsKept p.E F.1, famNum P ≠ 0 :=
  (a_change_carries_states_on p.N p.L p.hN p.hL p.E ((the_bills_say eps heps T hT p.N p.L p.hN p.hL p.E).2.1 p.all) F).1

end APFSib.ClosingOnTheOccupant
