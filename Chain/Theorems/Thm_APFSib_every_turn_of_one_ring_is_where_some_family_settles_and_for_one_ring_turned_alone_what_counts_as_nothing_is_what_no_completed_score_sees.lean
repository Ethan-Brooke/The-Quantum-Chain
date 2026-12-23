/-
name: APFSib_every_turn_of_one_ring_is_where_some_family_settles_and_for_one_ring_turned_alone_what_counts_as_nothing_is_what_no_completed_score_sees
title: Every turn of one ring is where some family settles, and for one ring turned alone what counts as nothing is what no completed score sees
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 with the circle exact, Closet 9f074a614, 22 December 2026, on the author's word to him of 11:17, "Let's strengthen the weak spots, esp circle";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. every_turn_of_a_ring_is_settled_at, every_turn_of_the_one_ring_is_settled_at.
 2. no_turn_exactly_when_every_signed_count_settles_where_it_began; the_count_after_a_loop.
 3. settled_one, the_action_on_the_one_ring_is_faithful: for the loops that turn one ring and leave the others, a family gives the ring no turn exactly
    when every completed score of the whole context settles where doing nothing scores.
note: The Auditor (287) passes the finite tests and the circle of settled scores. What the settled families are physically is with the author. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTurnASettledFamilyGivesOneRingAndTheSettledFamiliesAsTheUnitaryGroupOfTheRings
import Theorems.Thm_APFSib_the_settled_families_are_told_apart_by_where_their_completed_scores_settle_and_every_unitary_turn_is_one
import Theorems.Thm_APFSib_turns_of_one_ring_that_leave_the_others_compose_and_are_undone_by_the_same_ring_turned_back
import Theorems.Thm_APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
import Theorems.Thm_APFSib_K3_on_the_rebuilt_occupant_its_clauses_together_on_the_fragment_of_K1_and_K2_with_the_circle_read_to_any_fineness_as_a_closure
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

theorem every_turn_of_a_ring_is_settled_at (r : Fin n) : Function.Surjective (ringSettledAt r) := by
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  intro u
  have hu : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  choose L S z a b c _ _ _ using fun k : ℕ => every_turn_is_had_as_near_as_two_over_N (n := n) u hu (k + 1) (by omega)
  let s : ℕ → loopGroup n := fun k => ⟨⟨turnOf (L k) (S k), mem_unitaryGroup_iff'.2 (turnOf_unitary _ _ (a k))⟩, L k, S k, a k, rfl⟩
  have ds : ∀ k, doing s k = z k • 1 := b
  have lz : Tendsto z atTop (nhds (u : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) c ?_
    have := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
    exact this
  have uu : ((u : ℂ) • (1 : Mt n))ᴴ * ((u : ℂ) • 1) = 1 := by
    rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, size_one_inv _ hu, one_smul]
  have t : Tendsto (doing s) atTop (nhds ((u : ℂ) • (1 : Mt n))) := by
    rw [show doing s = fun k => z k • (1 : Mt n) from funext ds]
    exact lz.smul_const _
  let s' : Settled n := ⟨s, (settles_exactly_when_what_it_does_settles s).2 ⟨⟨_, mem_unitaryGroup_iff'.2 uu⟩, t⟩⟩
  refine ⟨⟨s', fun k => ⟨z k, by show doing s k *ᵥ _ = _; rw [ds, smul_mulVec, one_mulVec]⟩⟩, ?_⟩
  apply Circle.ext
  show ((settledAt n s' : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) r r = u
  rw [settled_at_unique s' ⟨_, mem_unitaryGroup_iff'.2 uu⟩ t]
  simp

/-- What a loop makes of the signed count, over its reference. -/
theorem the_count_after_a_loop (r : Fin n) (L : ℕ) (S : List (List (RMove n))) (P : List (Outs n)) :
    signedCount r (endsAfter S P) / L = shown ((turnOf L S *ᵥ famNum P) r) := by
  rw [signed_count_is_shown, endsAfter_num, turnOf, smul_mulVec, Pi.smul_apply]
  simp only [shown, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

/-- **7. And what tells them apart is the ring's own signed count.** A settled family gives ring `r` no turn exactly when the
signed count of every family of preparations settles, over the reference, where it began. -/
theorem no_turn_exactly_when_every_signed_count_settles_where_it_began (r : Fin n) (s : SettledAlone r) :
    s ∈ (ringSettledAt r).ker ↔ ∀ P : List (Outs n), Tendsto (fun k => shown ((doing s.1.1 k *ᵥ famNum P) r)) atTop (nhds (signedCount r P)) := by
  set Un := ((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) with hU
  have sc : Continuous shown := by unfold shown; fun_prop
  have row : ∀ v : Fin n → ℂ, (Un *ᵥ v) r = Un r r * v r := by
    -- a unitary matrix whose column `r` is on ring `r` alone has its row there alone too
    have u : Un * Unᴴ = 1 := mem_unitaryGroup_iff.1 (settledAt n s.1).2
    have b := congrFun (congrFun u r) r
    rw [Matrix.mul_apply, one_apply_eq] at b
    have b2 : ∑ j, ‖Un r j‖ ^ 2 = 1 := by
      have : ((∑ j, ‖Un r j‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← b]; push_cast; refine Finset.sum_congr rfl fun j _ => ?_
        rw [conjTranspose_apply, Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
      exact_mod_cast this
    have rr := (settled_alone r s).2
    have others : ∀ j, j ≠ r → Un r j = 0 := by
      intro j hj
      have h1 : ‖Un r r‖ ^ 2 + ‖Un r j‖ ^ 2 ≤ 1 := by
        rw [← b2, ← Finset.sum_pair (f := fun j => ‖Un r j‖ ^ 2) hj.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      rw [rr] at h1
      have : ‖Un r j‖ = 0 := by nlinarith [norm_nonneg (Un r j)]
      exact norm_eq_zero.1 this
    intro v
    rw [mulVec, dotProduct, Finset.sum_eq_single r (fun j _ hj => by rw [others j hj, zero_mul]) (by simp)]
  have lim : ∀ P : List (Outs n), Tendsto (fun k => shown ((doing s.1.1 k *ᵥ famNum P) r)) atTop (nhds (shown (Un r r * famNum P r))) := by
    intro P
    have c : Continuous fun M : Mt n => shown ((M *ᵥ famNum P) r) := by
      have d : Continuous fun M : Mt n => (M *ᵥ famNum P) r := (continuous_apply r).comp (Continuous.matrix_mulVec continuous_id continuous_const)
      exact sc.comp d
    have := (c.tendsto _).comp (it_settles_there s.1)
    rwa [← hU, row] at this
  rw [MonoidHom.mem_ker]
  constructor
  · intro h P
    have : Un r r = 1 := congrArg (fun c : Circle => (c : ℂ)) h
    have l := lim P
    rwa [this, one_mul, ← signed_count_is_shown] at l
  · intro h
    apply Circle.ext
    show Un r r = 1
    have e : ∀ P : List (Outs n), shown (Un r r * famNum P r) = shown (famNum P r) := fun P => by
      rw [← signed_count_is_shown]; exact tendsto_nhds_unique (lim P) (h P)
    have e1 := e [fun _ => false]
    have e2 := e [cknock fun _ => false]
    have f1 : famNum [(fun _ => false : Outs n)] r = 1 := by simp [famNum, phases, ph]
    have f2 : famNum [cknock (fun _ => false : Outs n)] r = Complex.I := by
      have := congrFun (famNum_knocked [(fun _ => false : Outs n)]) r
      rw [Pi.smul_apply, f1, smul_eq_mul, mul_one] at this; exact this
    rw [f1] at e1; rw [f2] at e2
    simp only [shown, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im] at e1 e2
    apply Complex.ext
    · rw [Complex.one_re]; linarith
    · rw [Complex.one_im]; linarith

end

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun Filter

variable {n : ℕ}

/-- It settles at a turn of the one ring that leaves the others. -/
theorem settled_one (r : Fin n) (s : SettledOne r) :
    ((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) = turnOne r (oneSettledAt r s : ℂ) := by
  show _ = turnOne r (((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) r r)
  set Un := ((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n)
  have l : ∀ i j, Tendsto (fun k => doing s.1.1 k i j) atTop (nhds (Un i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (it_settles_there s.1) i) j
  choose z hz using s.2
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = r
    · subst hi; simp [turnOne]
    · have : (fun k => doing s.1.1 k i i) = fun _ => 1 := by funext k; rw [hz k]; simp [turnOne, hi]
      have m := l i i; rw [this] at m
      rw [← tendsto_nhds_unique tendsto_const_nhds m]; simp [turnOne, hi]
  · have : (fun k => doing s.1.1 k i j) = fun _ => 0 := by funext k; rw [hz k]; simp [turnOne, hij]
    have m := l i j; rw [this] at m
    rw [← tendsto_nhds_unique tendsto_const_nhds m]; simp [turnOne, hij]

/-- **1. The action on the one ring is faithful.** Such a family gives the ring no turn exactly when every completed score of
the whole context settles where doing nothing scores. So what is counted as nothing here is just what no completed score sees. -/
theorem the_action_on_the_one_ring_is_faithful (r : Fin n) (s : SettledOne r) :
    s ∈ (oneSettledAt r).ker ↔ ∀ o p : Outs n, Tendsto (fun k => table n (doing s.1.1 k) o p - table n 1 o p) atTop (nhds 0) := by
  have a := settled_alike_exactly_when_scored_alike s.1 1
  have one : ∀ k, doing (1 : Settled n).1 k = 1 := fun _ => rfl
  simp only [one, map_one] at a
  rw [← a, MonoidHom.mem_ker]
  constructor
  · intro h; apply Subtype.ext; rw [settled_one, h]; exact turnOne_one r
  · intro h
    apply Circle.ext
    show ((settledAt n s.1 : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) r r = 1
    rw [h]; exact one_apply_eq r

theorem every_turn_of_the_one_ring_is_settled_at (r : Fin n) : Function.Surjective (oneSettledAt r) := by
  intro u
  have hu : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  choose w w0 c using fun k : ℕ => squares_come_near_every_turn u hu (1 / ((k : ℝ) + 1)) (by positivity)
  let z : ℕ → ℂ := fun k => (w k).toComplex ^ 2 / ((w k).norm : ℂ)
  have hz : ∀ k, turnOne r (z k) ∈ LoopTurns n := fun k => (one_ring_turned_against_the_others r).1 (w k) (w0 k)
  choose L S a b using hz
  let s : ℕ → loopGroup n := fun k => ⟨⟨turnOf (L k) (S k), mem_unitaryGroup_iff'.2 (turnOf_unitary _ _ (a k))⟩, L k, S k, a k, rfl⟩
  have ds : ∀ k, doing s k = turnOne r (z k) := b
  have lz : Tendsto z atTop (nhds (u : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (c k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have uu : (turnOne r (u : ℂ) : Mt n)ᴴ * turnOne r (u : ℂ) = 1 := by rw [turnOne_adj, turnOne_mul, size_one_inv _ hu, turnOne_one]
  have ct : Continuous fun z : ℂ => (turnOne r z : Mt n) := by
    refine continuous_matrix fun i j => ?_
    simp only [turnOne, diagonal_apply]; split_ifs <;> fun_prop
  have t : Tendsto (doing s) atTop (nhds (turnOne r (u : ℂ) : Mt n)) := by
    rw [show doing s = fun k => (turnOne r (z k) : Mt n) from funext ds]; exact (ct.tendsto _).comp lz
  let s' : Settled n := ⟨s, (settles_exactly_when_what_it_does_settles s).2 ⟨⟨_, mem_unitaryGroup_iff'.2 uu⟩, t⟩⟩
  refine ⟨⟨s', fun k => ⟨z k, ds k⟩⟩, ?_⟩
  apply Circle.ext
  show ((settledAt n s' : Matrix.unitaryGroup (Fin n) ℂ) : Mt n) r r = u
  rw [settled_at_unique s' ⟨_, mem_unitaryGroup_iff'.2 uu⟩ t]; simp [turnOne]

end

end APFSib.K3OnTheOccupant
