/-
name: APFSib_a_question_of_one_member_asked_of_a_pair_is_answered_as_if_it_were_alone_and_nothing_done_to_the_other_member_changes_it
title: A question of one member asked of a pair is answered as if it were alone, and nothing done to the other member changes it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K4 on the rebuilt occupant, Closet 6467fb5fa, 22 December 2026, on the author's word to him of 12:08, "We got k3. Let's roll on k4!";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. every_pair_is_made_from_the_seat, by a run of each member.
 2. either_order_is_one_run_of_the_context: the two members' runs and a test are one allowed run, in either order, with the same records and bill.
 3. one_members_question_is_answered_as_alone, the_other_members_question_is_answered_as_alone, in shares of whole bills.
 4. nothing_done_to_the_other_changes_it, nothing_done_to_the_first_changes_the_other, on whatever the context holds, pairs or not.
 5. one_held_state_is_no_pair: one hold takes a pair to a state that is no pair.
 6. families_side_by_side_are_two_members: k preparations held side by side, with one run on each, are two members of this kind.
note: Sib: the held state that is no pair is of two members of one occupant. No entanglement of two occupants is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatTheContextHoldsAtOneRingOfTheFirstMember
import Theorems.Thm_APFSib_the_two_members_readouts_commute_share_one_quarter_turn_and_generate_every_readout_and_the_composite_is_the_whole_complex_tensor_product
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_every_merged_score_is_one_run_with_one_bill_when_the_members_are_held_side_by_side_on_rings_of_their_own
import Definitions.Def_APFSib_FormalSumsOfAMembersRunsDoneOnTheContextOneMembersRunsAfterTheOthersAndFamiliesTakenPairByPair
import Definitions.Def_APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll

set_option autoImplicit false

namespace APFSib.K4OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

open scoped Kronecker ComplexOrder

variable {m n : ℕ}

theorem doneTo_two {k : ℕ} (v w : List (RMove k)) (o : Outs k) : doneTo (holdsOf (v ++ w)) o = doneTo (holdsOf v) (doneTo (holdsOf w) o) := by
  refine phases_tell_all ?_
  rw [a_run_does_what_its_matrix_does, ract_app, a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, mulVec_mulVec]

/-- **19. Every pair is made from the seat** by a run of the first member and a run of the second. -/
theorem every_pair_is_made_from_the_seat (a : Outs m) (b : Outs n) : ∃ (v : List (RMove m)) (v' : List (RMove n)),
    doneTo (holdsOf (firstRun n v)) (doneTo (holdsOf (secondRun m v')) (fun _ => true)) = across a b := by
  obtain ⟨v, hv⟩ := every_reading_is_prepared_by_a_run a
  obtain ⟨u, hu⟩ := every_reading_is_prepared_by_a_run b
  obtain ⟨t, ht⟩ := the_turn_right_round_is_a_run (n := n)
  have seat : (fun _ => true : Outs (m * n)) = across (fun _ => true : Outs m) (fun _ => false : Outs n) :=
    alike_ring_by_ring fun i j => by rw [a_pair_reads_the_product]; simp [phases, ph]
  have back : doneTo (holdsOf t) (fun _ => false : Outs n) = fun _ => true := phases_tell_all <| by
    rw [a_run_does_what_its_matrix_does, ht, neg_mulVec, one_mulVec]; funext r; simp [phases, ph]
  refine ⟨v, u ++ t, ?_⟩
  rw [seat, ((the_members_runs_on_a_pair v (u ++ t)).1 _ _).2, ((the_members_runs_on_a_pair v (u ++ t)).1 _ _).1, hv, doneTo_two, back, hu]

/-- **20. The two members' runs and a test are one run of the context, in either order.** Take a state of the occupant with no
record kept that reads as the pair `a, b`. Run the first member, run the second, run any test, and draw what then reads
marked. Or run the second first. Each is one word of the context, and it is allowed there. The records drawn are the same, those of
the test on the pair of the two members' ends, and so is the bill. -/
theorem either_order_is_one_run_of_the_context (M : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)
    (a : Outs m) (b : Outs n) (w : List (RMove m)) (w' : List (RMove n)) (t : List (Hold (m * n))) :
    let l := holdsOf (firstRun n w) ++ (holdsOf (secondRun m w') ++ t)
    let l' := holdsOf (secondRun m w') ++ (holdsOf (firstRun n w) ++ t)
    let S := marked (doneTo t (across (doneTo (holdsOf w) a) (doneTo (holdsOf w') b)))
    (∃ x : StM M (m * n), x.2 = ∅ ∧ readAgainst (M.outs (m * n) x.1) = across a b) ∧
      ∀ x : StM M (m * n), x.2 = ∅ → readAgainst (M.outs (m * n) x.1) = across a b →
        (∃ y : StM M (m * n), Executes (stepM M) (testWord l S) x y ∧ y.2 = S) ∧ CtM M e C (m * n) x ⟨m * n, testWord l S⟩ ∧
        (∃ y : StM M (m * n), Executes (stepM M) (testWord l' S) x y ∧ y.2 = S) ∧ CtM M e C (m * n) x ⟨m * n, testWord l' S⟩ ∧
        resource (m * n) ⟨m * n, testWord l S⟩ = resource (m * n) ⟨m * n, testWord l' S⟩ ∧
        calibration e (m * n) (resource (m * n) ⟨m * n, testWord l S⟩) = e * S.card := by
  intro l l' S
  refine ⟨?_, fun x hx hr => ?_⟩
  · obtain ⟨x, hx⟩ := M.every (m * n) (place (across a b))
    exact ⟨(x, ∅), rfl, by rw [hx, every_combination_is_held]⟩
  · have r := the_members_runs_on_a_pair (m := m) (n := n) w w'
    have e1 : doneTo l (across a b) = doneTo t (across (doneTo (holdsOf w) a) (doneTo (holdsOf w') b)) := by
      show doneTo (_ ++ (_ ++ _)) _ = _
      rw [doneTo_append, doneTo_append, (r.1 _ _).1, (r.1 _ _).2]
    have e2 : doneTo l' (across a b) = doneTo t (across (doneTo (holdsOf w) a) (doneTo (holdsOf w') b)) := by
      show doneTo (_ ++ (_ ++ _)) _ = _
      rw [doneTo_append, doneTo_append, (r.1 _ _).2, (r.1 _ _).1]
    have h1 := the_completed_run M e C hC l x hx
    have h2 := the_completed_run M e C hC l' x hx
    rw [hr, e1] at h1
    rw [hr, e2] at h2
    obtain ⟨⟨_, y, _, _, y1, y2, _⟩, c1, b1⟩ := h1
    obtain ⟨⟨_, y', _, _, y1', y2', _⟩, c2, _⟩ := h2
    refine ⟨⟨y, y1, y2⟩, c1, ⟨y', y1', y2'⟩, c2, ?_, b1⟩
    unfold resource
    rw [kept_is_drawn, kept_is_drawn, testWord_draws, testWord_draws]

theorem two_ended_of_products (f f' : Fin m → ℂ) (g g' : Fin n → ℂ) (y y' : Fin (m * n) → ℂ)
    (hy : ∀ i j, y (ringAt (i, j)) = f i * g j) (hy' : ∀ i j, y' (ringAt (i, j)) = f' i * g' j)
    (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    star y' ⬝ᵥ ((inFirst n X * inSecond m Y) *ᵥ y) = (star f' ⬝ᵥ (X *ᵥ f)) * (star g' ⬝ᵥ (Y *ᵥ g)) := by
  have kr : ∀ i j, ((inFirst n X * inSecond m Y) *ᵥ y) (ringAt (i, j)) = (X *ᵥ f) i * (Y *ᵥ g) j := by
    intro i j
    rw [both_together]
    simp only [mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp (ringAt (m := m) (n := n)), Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [hy, Equiv.symm_apply_apply, kroneckerMap_apply]; ring
  rw [dotProduct, ← Equiv.sum_comp (ringAt (m := m) (n := n)), Fintype.sum_prod_type, dotProduct, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [kr, Pi.star_apply, hy', star_mul', Pi.star_apply, Pi.star_apply]; ring

theorem twoEnded_is {k : ℕ} (x y : Fin k → ℂ) (Z : Matrix (Fin k) (Fin k) ℂ) : twoEnded x y Z = (star y ⬝ᵥ (Z *ᵥ x)).re := rfl

/-- **21. The completed scores of pairs.** The number that a pair scores with a pair, a run of each member between, is the
product of the two members' numbers; the score is its real part. -/
theorem pairs_score_the_product (eps : ℝ) (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o)
    (a a' : Outs m) (b b' : Outs n) (w : List (RMove m)) (w' : List (RMove n)) :
    runScore eps T [across a' b'] [firstRun n w ++ secondRun m w'] [across a b] =
      eps * ((star (phases a') ⬝ᵥ (ract w *ᵥ phases a)) * (star (phases b') ⬝ᵥ (ract w' *ᵥ phases b))).re := by
  have one : ∀ {k : ℕ} (o : Outs k), famNum [o] = phases o := fun o => by simp [famNum]
  rw [runScore_eq eps T hT, one, one, show runNum [firstRun n w ++ secondRun m w'] = ract (firstRun n w ++ secondRun m w') by simp [runNum],
    ract_app, (a_members_run_in_the_context w w').1, (a_members_run_in_the_context w w').2]
  congr 1
  exact congrArg Complex.re (two_ended_of_products _ _ _ _ _ _ (a_pair_reads_the_product a b) (a_pair_reads_the_product a' b') _ _)

variable (eps : ℝ) (T₁ : Outs m → List (Hold m)) (h₁ : ∀ o, Tests (T₁ o) o)
  (T : Outs (m * n) → List (Hold (m * n))) (hT : ∀ o, Tests (T o) o)

include h₁ hT in
/-- **22. One member's question is answered as if it were alone.** Ask the question on the context, of two families of
preparations taken pair by pair: it returns what it returns on the first member's own context, whatever the second holds. -/
theorem one_members_question_is_answered_as_alone (L : ℕ) (F : List (Outs m)) (G : List (Outs n)) (hG : famNum G ≠ 0)
    (S : List (List (RMove m))) :
    shareAt eps T L (pairs F G) (S.map (firstRun n)) = shareAt eps T₁ L F S := by
  have size : (star (famNum G) ⬝ᵥ famNum G).im = 0 := by
    have := (Complex.le_def.1 (dotProduct_star_self_nonneg (famNum G))).2
    simpa using this.symm
  have big : 0 < (star (famNum G) ⬝ᵥ famNum G).re := (Complex.lt_def.1 (dotProduct_star_self_pos_iff.2 hG)).1
  have key : ∀ X : Matrix (Fin m) (Fin m) ℂ, twoEnded (famNum (pairs F G)) (famNum (pairs F G)) (inFirst n X) =
      twoEnded (famNum F) (famNum F) X * (star (famNum G) ⬝ᵥ famNum G).re := by
    intro X
    have := two_ended_of_products _ _ _ _ _ _ (pairs_num F G) (pairs_num F G) X 1
    rw [map_one, mul_one, one_mulVec] at this
    rw [twoEnded_is, this, Complex.mul_re, size, mul_zero, sub_zero]; rfl
  have k1 := key 1
  rw [map_one] at k1
  have pay : ∀ S : List (List (RMove m)), paidAt eps T L (pairs F G) (S.map (firstRun n)) =
      paidAt eps T₁ L F S * (star (famNum G) ⬝ᵥ famNum G).re := fun S => by
    rw [paidAt_eq eps T hT, paidAt_eq eps T₁ h₁, (runNum_lift S []).1, key, k1]; ring
  have ref : reference (m * n) L = (reference m L).map (firstRun n) := by simp [reference, firstRun]
  rw [shareAt, shareAt, pay, ref, pay, mul_div_mul_right _ _ big.ne']

include hT in
/-- The same of the second member's question, whatever the first holds. -/
theorem the_other_members_question_is_answered_as_alone (T₂ : Outs n → List (Hold n)) (h₂ : ∀ o, Tests (T₂ o) o) (L : ℕ)
    (F : List (Outs m)) (hF : famNum F ≠ 0) (G : List (Outs n)) (S : List (List (RMove n))) :
    shareAt eps T L (pairs F G) (S.map (secondRun m)) = shareAt eps T₂ L G S := by
  have size : (star (famNum F) ⬝ᵥ famNum F).im = 0 := by
    have := (Complex.le_def.1 (dotProduct_star_self_nonneg (famNum F))).2
    simpa using this.symm
  have big : 0 < (star (famNum F) ⬝ᵥ famNum F).re := (Complex.lt_def.1 (dotProduct_star_self_pos_iff.2 hF)).1
  have key : ∀ Y : Matrix (Fin n) (Fin n) ℂ, twoEnded (famNum (pairs F G)) (famNum (pairs F G)) (inSecond m Y) =
      twoEnded (famNum G) (famNum G) Y * (star (famNum F) ⬝ᵥ famNum F).re := by
    intro Y
    have := two_ended_of_products _ _ _ _ _ _ (pairs_num F G) (pairs_num F G) 1 Y
    rw [map_one, one_mul, one_mulVec] at this
    rw [twoEnded_is, this, Complex.mul_re, size, zero_mul, sub_zero, mul_comm]; rfl
  have k1 := key 1
  rw [map_one] at k1
  have pay : ∀ S : List (List (RMove n)), paidAt eps T L (pairs F G) (S.map (secondRun m)) =
      paidAt eps T₂ L G S * (star (famNum F) ⬝ᵥ famNum F).re := fun S => by
    rw [paidAt_eq eps T hT, paidAt_eq eps T₂ h₂, (runNum_lift [] S).2, key, k1]; ring
  have ref : reference (m * n) L = (reference n L).map (secondRun m) := by simp [reference, secondRun]
  rw [shareAt, shareAt, pay, ref, pay, mul_div_mul_right _ _ big.ne']

include hT in
/-- **23. Nothing done to the other member changes it.** Whatever family of readings the context has, pairs or not, a run
of the second member leaves what every question of the first returns as it was. -/
theorem nothing_done_to_the_other_changes_it (L : ℕ) (Q : List (Outs (m * n))) (S : List (List (RMove m))) (w' : List (RMove n)) :
    shareAt eps T L (Q.map (doneTo (holdsOf (secondRun m w')))) (S.map (firstRun n)) = shareAt eps T L Q (S.map (firstRun n)) := by
  have key : ∀ X : Matrix (Fin m) (Fin m) ℂ, twoEnded (famNum (Q.map (doneTo (holdsOf (secondRun m w')))))
      (famNum (Q.map (doneTo (holdsOf (secondRun m w'))))) (inFirst n X) = twoEnded (famNum Q) (famNum Q) (inFirst n X) := by
    intro X
    rw [twoEnded_is, twoEnded_is]
    rw [runs_of_a_family, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    congr 3
    rw [(a_members_run_in_the_context [] w').2, mul_assoc, (clause_25_they_commute X (ract w')).eq, ← mul_assoc, ← star_eq_conjTranspose, ← map_star,
      ← map_mul, star_eq_conjTranspose, ract_unitary, map_one, one_mul]
  have k1 := key 1
  rw [map_one] at k1
  have pay : ∀ S : List (List (RMove m)), paidAt eps T L (Q.map (doneTo (holdsOf (secondRun m w')))) (S.map (firstRun n)) =
      paidAt eps T L Q (S.map (firstRun n)) := fun S => by
    rw [paidAt_eq eps T hT, paidAt_eq eps T hT, (runNum_lift S []).1, key, k1]
  have ref : reference (m * n) L = (reference m L).map (firstRun n) := by simp [reference, firstRun]
  rw [shareAt, shareAt, pay, ref, pay]

include hT in
/-- The same with the members changed over. -/
theorem nothing_done_to_the_first_changes_the_other (L : ℕ) (Q : List (Outs (m * n))) (S : List (List (RMove n))) (w : List (RMove m)) :
    shareAt eps T L (Q.map (doneTo (holdsOf (firstRun n w)))) (S.map (secondRun m)) = shareAt eps T L Q (S.map (secondRun m)) := by
  have key : ∀ Y : Matrix (Fin n) (Fin n) ℂ, twoEnded (famNum (Q.map (doneTo (holdsOf (firstRun n w)))))
      (famNum (Q.map (doneTo (holdsOf (firstRun n w))))) (inSecond m Y) = twoEnded (famNum Q) (famNum Q) (inSecond m Y) := by
    intro Y
    rw [twoEnded_is, twoEnded_is]
    rw [runs_of_a_family, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    congr 3
    rw [(a_members_run_in_the_context w []).1, mul_assoc, ← (clause_25_they_commute (ract w) Y).eq, ← mul_assoc, ← star_eq_conjTranspose,
      ← map_star, ← map_mul, star_eq_conjTranspose, ract_unitary, map_one, one_mul]
  have k1 := key 1
  rw [map_one] at k1
  have pay : ∀ S : List (List (RMove n)), paidAt eps T L (Q.map (doneTo (holdsOf (firstRun n w)))) (S.map (secondRun m)) =
      paidAt eps T L Q (S.map (secondRun m)) := fun S => by
    rw [paidAt_eq eps T hT, paidAt_eq eps T hT, (runNum_lift [] S).2, key, k1]
  have ref : reference (m * n) L = (reference n L).map (secondRun m) := by simp [reference, secondRun]
  rw [shareAt, shareAt, pay, ref, pay]

/-- **24. One held state that is no pair.** With two rings or more to each member, one hold takes a pair to a state of the
context whose number is no product of a number of the first and a number of the second. -/
theorem one_held_state_is_no_pair (hm : 2 ≤ m) (hn : 2 ≤ n) : ∃ (H : Hold (m * n)) (q : Outs (m * n)),
    H.act (across (fun _ => false : Outs m) (fun _ => false : Outs n)) = q ∧
      ∀ (f : Fin m → ℂ) (g : Fin n → ℂ), ¬∀ i j, phases q (ringAt (i, j)) = f i * g j := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  let H : Hold (m * n) := ⟨1, fun _ => false, fun r => decide (r = ringAt (i1, j1))⟩
  refine ⟨H, _, rfl, fun f g h => ?_⟩
  have v : ∀ i j, phases (H.act (across (fun _ => false : Outs m) (fun _ => false : Outs n))) (ringAt (i, j)) =
      if i = i1 ∧ j = j1 then -1 else 1 := by
    intro i j
    rw [unit_of_a_hold]
    show unitOf false (decide (ringAt (i, j) = ringAt (i1, j1))) * phases _ (ringAt (i, j)) = _
    rw [a_pair_reads_the_product]
    by_cases c : i = i1 ∧ j = j1
    · rw [if_pos c, c.1, c.2]; simp [unitOf, phases, ph]
    · have : ringAt (i, j) ≠ ringAt (i1, j1) := fun e => c (Prod.ext_iff.1 (ringAt.injective e))
      rw [if_neg c, decide_eq_false this]; simp [unitOf, phases, ph]
  have ne : i0 ≠ i1 := by simp [i0, i1]
  have ne' : j0 ≠ j1 := by simp [j0, j1]
  have a := h i0 j0; have b := h i0 j1; have c := h i1 j0; have d := h i1 j1
  rw [v] at a b c d
  simp only [ne, ne', false_and, and_false, if_false, and_self, if_true] at a b c d
  have : (1 : ℂ) * -1 = 1 * 1 := by
    calc (1 : ℂ) * -1 = (f i0 * g j0) * (f i1 * g j1) := by rw [← a, ← d]
      _ = (f i0 * g j1) * (f i1 * g j0) := by ring
      _ = 1 * 1 := by rw [← b, ← c]
  norm_num at this

theorem rows_run (w : List (RMove n)) (q : Outs (m * n)) (j : Fin m) :
    rowAt (doneTo (holdsOf (secondRun m w)) q) j = doneTo (holdsOf w) (rowAt q j) := by
  refine phases_tell_all (funext fun i => ?_)
  rw [a_run_does_what_its_matrix_does]
  show phases (doneTo (holdsOf (secondRun m w)) q) (ringAt (j, i)) = _
  rw [a_run_does_what_its_matrix_does, (a_members_run_in_the_context [] w).2, inSecond_apply]
  simp only [mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (ringAt (m := m) (n := n)), Fintype.sum_prod_type, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Equiv.symm_apply_apply, kroneckerMap_apply, one_apply_eq, one_mul]; rfl
  · intro j' _ h
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [Equiv.symm_apply_apply, kroneckerMap_apply, one_apply_ne (Ne.symm h)]; simp
  · simp

theorem start_reads : ∀ (L : Members n) (j : ℕ) (hj : j < L.length) (i : Fin n) (r : Fin (rings n L.length)) (_ : r.val = i.val + n * j)
    (x : Bool), start L (r, x) = (L[j]).2 (i, x)
  | b :: L, j, hj, i, r, hr, x => by
      show beside b.2 (start L) (r, x) = _
      cases j with
      | zero =>
          have : r = Fin.castAdd (rings n L.length) i := Fin.ext (by simpa using hr)
          rw [this]; simp [beside]
      | succ j =>
          have lt : i.val + n * j < rings n L.length := by
            have h := r.isLt
            change r.val < n + rings n L.length at h
            rw [hr, Nat.mul_succ] at h; omega
          have : r = Fin.natAdd n ⟨i.val + n * j, lt⟩ := Fin.ext (by rw [hr, Nat.mul_succ]; simp [Fin.natAdd]; omega)
          rw [this, beside, Fin.addCases_right]
          exact start_reads L j (Nat.lt_of_succ_lt_succ hj) i ⟨i.val + n * j, lt⟩ rfl x

theorem finish_reads : ∀ (L : Members n) (j : ℕ) (hj : j < L.length) (i : Fin n) (r : Fin (rings n L.length)) (_ : r.val = i.val + n * j)
    (x : Bool), finish L (r, x) = doneTo (L[j]).1 (L[j]).2 (i, x)
  | b :: L, j, hj, i, r, hr, x => by
      show beside (doneTo b.1 b.2) (finish L) (r, x) = _
      cases j with
      | zero =>
          have : r = Fin.castAdd (rings n L.length) i := Fin.ext (by simpa using hr)
          rw [this]; simp [beside]
      | succ j =>
          have lt : i.val + n * j < rings n L.length := by
            have h := r.isLt
            change r.val < n + rings n L.length at h
            rw [hr, Nat.mul_succ] at h; omega
          have : r = Fin.natAdd n ⟨i.val + n * j, lt⟩ := Fin.ext (by rw [hr, Nat.mul_succ]; simp [Fin.natAdd]; omega)
          rw [this, beside, Fin.addCases_right]
          exact finish_reads L j (Nat.lt_of_succ_lt_succ hj) i ⟨i.val + n * j, lt⟩ rfl x

/-- **25. The composites the fragment already uses are these.** Hold `k` preparations side by side in one context and run
one run on each, as K1 to K3 do with a merged family. The same rings, in the same order, are two members in one context:
which member it is, and that member's own rings. What is held there is the preparations row by row, and what the family's
run gives is what the second member's run gives. -/
theorem families_side_by_side_are_two_members (w : List (RMove n)) (P : List (Outs n)) :
    let L : Members n := P.map fun p => (holdsOf w, p)
    let q : Outs (P.length * n) := fun p => P.get (ringAt.symm p.1).1 ((ringAt.symm p.1).2, p.2)
    ∃ h : P.length * n = rings n L.length, ∀ (r : Fin (P.length * n)) (x : Bool),
      start L (Fin.cast h r, x) = q (r, x) ∧ finish L (Fin.cast h r, x) = doneTo (holdsOf (secondRun P.length w)) q (r, x) := by
  intro L q
  have len : L.length = P.length := by simp [L]
  refine ⟨by rw [rings_eq, len], fun r x => ?_⟩
  obtain ⟨⟨j, i⟩, rfl⟩ := ringAt.surjective r
  have hj : j.val < L.length := by rw [len]; exact j.isLt
  have hq : rowAt q j = P.get j := by
    funext p; show P.get (ringAt.symm (ringAt (j, p.1))).1 ((ringAt.symm (ringAt (j, p.1))).2, p.2) = _
    rw [Equiv.symm_apply_apply]
  have hL : L[j.val] = (holdsOf w, P.get j) := by simp [L]
  constructor
  · rw [start_reads L j.val hj i _ (by simp [ringAt]) x, hL]
    exact (congrFun hq (i, x)).symm
  · rw [finish_reads L j.val hj i _ (by simp [ringAt]) x, hL]
    show doneTo (holdsOf w) (P.get j) (i, x) = rowAt (doneTo (holdsOf (secondRun P.length w)) q) j (i, x)
    rw [rows_run, hq]

end APFSib.K4OnTheOccupant
