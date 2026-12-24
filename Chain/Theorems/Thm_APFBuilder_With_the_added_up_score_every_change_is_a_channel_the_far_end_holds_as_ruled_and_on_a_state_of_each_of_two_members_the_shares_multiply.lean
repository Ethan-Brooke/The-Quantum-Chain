/-
name: APFBuilder_With_the_added_up_score_every_change_is_a_channel_the_far_end_holds_as_ruled_and_on_a_state_of_each_of_two_members_the_shares_multiply
title: With the added up score every change is a channel the far end holds as ruled and on a state of each of two members the shares multiply
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Results of Sib and the builder already on the tree, said again with a family scored by its members own scores added up (record 276, Auditor 316; after Sibs trial of 23 December and builder/673), 23 December 2026. No landed file is changed. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 every_change_is_a_channel, every_measurement_is_approached, every_channel_is_approached, the_far_end_as_ruled, the_two_members_compose, shares_of_each_multiply.
note: A familys score is its members own scores added up (record 276, a disclosed reading on the fixed fragment). It is the older score, number for number. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_With_a_family_scored_by_its_members_own_scores_added_up_it_is_told_by_its_net_counts_and_the_first_facts_on_scores_shares_and_the_readout_hold_as_they_did
import Definitions.Def_APFBuilder_TheFragmentItsSoundFormItsChangesAndTwoMembersTogetherOnTheAddedUpScore
import Definitions.Def_APFBuilder_AFamilysScoreAsItsMembersOwnScoresAddedUpAndWhatTheEndsSayBuiltOnIt
import Theorems.Thm_APFSib_every_change_of_the_fragment_is_a_channel_acting_on_the_states_matrices
import Theorems.Thm_APFSib_every_density_every_finite_measurement_and_every_channel_is_approached_by_the_fragments_states_questions_and_changes_so_the_far_end_as_ruled_holds
import Theorems.Thm_APFSib_the_closing_theorem_on_the_rebuilt_occupant_Paper_5s_six_items_together_on_members_of_every_number_of_rings_with_the_share_of_whole_bills_as_the_trace_rule

set_option autoImplicit false

section

namespace APFBuilder.AddedUp

open APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker

variable {m n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- **5. Item (vi).** Every change acts through matrices whose squares sum to the unit. -/
theorem every_change_is_a_channel : APFTarget.ProcessRep (sound eps heps T hT) (changes eps heps T hT) := by
  intro p
  have h1 := (the_bills_say eps heps T hT p.N p.L p.hN p.hL p.E).2.1 p.all
  have c0 : (0 : ℝ) < p.N * p.L ^ 2 := by have := p.hN; have := p.hL; positivity
  let s : ℝ := (Real.sqrt (p.N * p.L ^ 2))⁻¹
  have ss : (s : ℂ) * s = ((1 / (p.N * p.L ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; simp only [s]; rw [← mul_inv, Real.mul_self_sqrt c0.le, one_div]
  refine ⟨p.E.length, fun i => (s : ℂ) • runNum p.E[i], ?_, fun F => ?_⟩
  · have : ∀ i : Fin p.E.length, APFTarget.ct ((s : ℂ) • runNum p.E[i]) * ((s : ℂ) • runNum p.E[i]) =
        ((1 / (p.N * p.L ^ 2) : ℝ) : ℂ) • ((runNum p.E[i])ᴴ * runNum p.E[i]) := fun i => by
      rw [show APFTarget.ct ((s : ℂ) • runNum p.E[i]) = ((s : ℂ) • runNum p.E[i])ᴴ from rfl, conjTranspose_smul, smul_mul_smul_comm,
        Complex.star_def, Complex.conj_ofReal, ss]
    refine (Finset.sum_congr rfl fun i _ => this i).trans ?_
    rw [← Finset.smul_sum, show (∑ i : Fin p.E.length, (runNum p.E[i])ᴴ * runNum p.E[i]) = (p.E.map fun S => (runNum S)ᴴ * runNum S).sum from
      Fin.sum_univ_fun_getElem p.E fun S => (runNum S)ᴴ * runNum S]
    exact h1
  · show rho (endsKept p.E F.1) = _
    have : ∀ i : Fin p.E.length, ((s : ℂ) • runNum p.E[i]) * rho F.1 * APFTarget.ct ((s : ℂ) • runNum p.E[i]) =
        ((1 / (p.N * p.L ^ 2) : ℝ) : ℂ) • (runNum p.E[i] * rho F.1 * (runNum p.E[i])ᴴ) := fun i => by
      rw [show APFTarget.ct ((s : ℂ) • runNum p.E[i]) = ((s : ℂ) • runNum p.E[i])ᴴ from rfl, conjTranspose_smul, smul_mul_assoc,
        smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal, ss]
    rw [(a_change_carries_states_on p.N p.L p.hN p.hL p.E h1 F).2, actOf_apply]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => this i).symm
    rw [← Finset.smul_sum]
    congr 1
    exact (Fin.sum_univ_fun_getElem p.E fun S => runNum S * rho F.1 * (runNum S)ᴴ).symm

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n r : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include heps hT in
/-- **6. Every finite quantum measurement is approached by questions asked together.** -/
theorem every_measurement_is_approached (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ) (hp : ∀ o, (Es o).PosSemidef) (h1 : ∑ o, Es o = 1)
    (ε : ℝ) (hε : 0 < ε) : ∃ (N L : ℕ) (E : Fin k → Event n), ∃ (hN : 1 ≤ N) (hL : 1 ≤ L), ∃ all : ∀ F : Kept n, ∑ o, share eps T N L (E o) F.1 = 1,
      ∀ o a b, ‖backOf (⟨k, N, L, E, hN, hL, all⟩ : Asked eps T).N L (E o) a b - Es o a b‖ < ε := by
  choose C hC using fun o => a_positive_matrix_is_a_square (hp o)
  let err : (Fin k → Matrix (Fin n) (Fin n) ℂ) → ℝ := fun B => ∑ o, bulk ((B o)ᴴ * B o - Es o)
  have cont : Continuous err := continuous_finsetSum _ fun o _ => bulk_continuous.comp
    ((((continuous_apply o).matrix_conjTranspose).matrix_mul (continuous_apply o)).sub continuous_const)
  obtain ⟨L, S, X, hL, hsum, he, hX⟩ := every_family_is_approached C (by rw [← h1]; exact Finset.sum_congr rfl fun o _ => (hC o).symm) err cont
    (by simp only [err, ← hC, sub_self]; simp [bulk]) (ε / 2) (by positivity)
  let E : Fin k → Event n := fun o => [S o] ++ if (o : ℕ) = 0 then X else []
  have bE : ∀ o, backOf 1 L (E o) = ((L : ℂ)⁻¹ • runNum (S o))ᴴ * ((L : ℂ)⁻¹ • runNum (S o)) + if (o : ℕ) = 0 then backOf 1 L X else 0 := fun o => by
    rw [show E o = [S o] ++ if (o : ℕ) = 0 then X else [] from rfl, backOf_append]
    congr 1
    · rw [backOf_squares, conjTranspose_smul, smul_mul_smul_comm, star_inv₀, Complex.star_def, Complex.conj_natCast, ← mul_inv, ← sq]
      simp [squares]
    · split_ifs
      · rfl
      · simp [backOf]
  have sum1 : 0 < k → ∑ o, backOf 1 L (E o) = 1 := fun hk => by
    rw [← hsum, backOf_append]
    simp only [bE, Finset.sum_add_distrib]
    congr 1
    · rw [backOf_squares, squares_ofFn, Finset.smul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [conjTranspose_smul, smul_mul_smul_comm, star_inv₀, Complex.star_def, Complex.conj_natCast, ← mul_inv, ← sq]
    · rw [Finset.sum_eq_single ⟨0, hk⟩ (fun o _ h => if_neg fun c => h (Fin.ext c)) (by simp)]; simp
  have all : ∀ F : Kept n, ∑ o, share eps T 1 L (E o) F.1 = 1 := fun F => by
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exfalso
        have a := rho_trace F
        rw [← mul_one (rho F.1), ← h1] at a
        simp at a
      · exact hk
    simp only [fun o => (the_share_is_a_trace eps heps T hT 1 L le_rfl hL (E o) F).1]
    rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, sum1 hk, mul_one, rho_trace F, Complex.one_re]
  refine ⟨1, L, E, le_rfl, hL, all, fun o a b => ?_⟩
  show ‖backOf 1 L (E o) a b - Es o a b‖ < ε
  have p1 : ‖(((L : ℂ)⁻¹ • runNum (S o))ᴴ * ((L : ℂ)⁻¹ • runNum (S o)) - Es o) a b‖ < ε / 2 :=
    ((entry_le_bulk _ a b).trans (Finset.single_le_sum (f := fun o => bulk (((L : ℂ)⁻¹ • runNum (S o))ᴴ * ((L : ℂ)⁻¹ • runNum (S o)) - Es o))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ o))).trans_lt he
  have p2 : ‖(if (o : ℕ) = 0 then backOf 1 L X else 0) a b‖ < ε / 2 := by
    split_ifs
    · exact (entry_le_bulk _ a b).trans_lt hX
    · simpa using hε
  rw [bE, show ∀ A B D : Matrix (Fin n) (Fin n) ℂ, (A + B) a b - D a b = (A - D) a b + B a b from fun A B D => by
    simp only [Matrix.add_apply, Matrix.sub_apply]; ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

include heps hT in
/-- **8. Every channel is approached by changes, on every state at once.** -/
theorem every_channel_is_approached (K : Fin r → Matrix (Fin n) (Fin n) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Change eps T, ∀ F : Kept n, ∀ a b, ‖rho (endsKept p.E F.1) a b - (∑ i, K i * rho F.1 * (K i)ᴴ) a b‖ < ε := by
  let err : (Fin r → Matrix (Fin n) (Fin n) ℂ) → ℝ := fun B => ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ‖B i a c * star (B i b d) - K i a c * star (K i b d)‖
  have en : ∀ i (a c : Fin n), Continuous fun B : Fin r → Matrix (Fin n) (Fin n) ℂ => B i a c := fun i a c =>
    (continuous_apply c).comp ((continuous_apply a).comp (continuous_apply i))
  have cont : Continuous err := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ => (((en i a c).mul (en i b d).star).sub continuous_const).norm
  obtain ⟨L, S, X, hL, hsum, he, hX⟩ := every_family_is_approached K hK err cont (by simp [err]) (ε / 2) (by positivity)
  let E : Event n := List.ofFn S ++ X
  have all := (the_bills_say eps heps T hT 1 L le_rfl hL E).2.2 hsum
  refine ⟨⟨1, L, E, le_rfl, hL, all⟩, fun F a b => ?_⟩
  show ‖rho (endsKept E F.1) a b - _‖ < ε
  rw [(a_change_carries_states_on 1 L le_rfl hL E hsum F).2]
  set ρ := rho F.1
  have small : ∀ c d, ‖ρ c d‖ ≤ 1 := fun c d => (entries_under_the_trace (rho_pos F.1) c d).trans (by rw [rho_trace F, Complex.one_re])
  let B : Fin r → Matrix (Fin n) (Fin n) ℂ := fun i => (L : ℂ)⁻¹ • runNum (S i)
  have split : actOf 1 L E ρ = (∑ i, B i * ρ * (B i)ᴴ) + actOf 1 L X ρ := by
    rw [actOf_apply, actOf_apply, List.map_append, List.sum_append, smul_add, List.map_ofFn, List.sum_ofFn, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B, Function.comp]
    rw [conjTranspose_smul, smul_mul_assoc, smul_mul_smul_comm, star_inv₀, Complex.star_def, Complex.conj_natCast, ← mul_inv, ← sq]
    congr 1; push_cast; rw [one_mul, one_div]
  have rest : ‖actOf 1 L X ρ a b‖ < ε / 2 := by
    have pX : (actOf 1 L X ρ).PosSemidef := by
      have l : ∀ X : Event n, ((X.map fun S => runNum S * ρ * (runNum S)ᴴ).sum).PosSemidef := fun X => by
        induction X with
        | nil => simpa using PosSemidef.zero
        | cons S X ih => rw [List.map_cons, List.sum_cons]; exact ((rho_pos F.1).mul_mul_conjTranspose_same (runNum S)).add ih
      rw [actOf_apply, Complex.coe_smul]; exact (l X).smul (by positivity)
    refine (entries_under_the_trace pX a b).trans_lt (lt_of_le_of_lt ?_ hX)
    rw [the_trace_of_what_it_makes, trace, Complex.re_sum]
    simp only [diag_apply, mul_apply]
    rw [bulk, Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => ?_
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (small c d)
  have main : ‖(∑ i, B i * ρ * (B i)ᴴ) a b - (∑ i, K i * ρ * (K i)ᴴ) a b‖ < ε / 2 := by
    refine lt_of_le_of_lt ?_ he
    have form : ∀ (A : Fin r → Matrix (Fin n) (Fin n) ℂ), (∑ i, A i * ρ * (A i)ᴴ) a b = ∑ i, ∑ c, ∑ d, A i a c * star (A i b d) * ρ c d := fun A => by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_apply]
      simp only [mul_apply, conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [form, form, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have one : ‖(∑ c, ∑ d, B i a c * star (B i b d) * ρ c d) - ∑ c, ∑ d, K i a c * star (K i b d) * ρ c d‖ ≤
        ∑ c, ∑ d, ‖B i a c * star (B i b d) - K i a c * star (K i b d)‖ := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      rw [← sub_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (small c d)
    refine one.trans ?_
    have nn : ∀ a b, 0 ≤ ∑ c, ∑ d, ‖B i a c * star (B i b d) - K i a c * star (K i b d)‖ := fun a b =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact (Finset.single_le_sum (f := fun b => ∑ c, ∑ d, ‖B i a c * star (B i b d) - K i a c * star (K i b d)‖) (fun b _ => nn a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ∑ c, ∑ d, ‖B i a c * star (B i b d) - K i a c * star (K i b d)‖)
        (fun a _ => Finset.sum_nonneg fun b _ => nn a b) (Finset.mem_univ a))
  rw [split, Matrix.add_apply, add_sub_right_comm]
  exact (norm_add_le _ _).trans_lt (by linarith)

include heps hT in
/-- **9. The far end as ruled, on every number of rings.** The fragment has a representation meeting items (i) to (iv) and
(vi), in which every positive contraction, density matrix and finite measurement is approached, and every unitary turn is
approached by a change. -/
theorem the_far_end_as_ruled : APFTarget.StrongTargetAsRuled (fragment eps heps T hT) (changes eps heps T hT) := by
  have meas : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, APFTarget.PosContraction (Es i)) → (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (M : Asked eps T) (σ : Fin M.k ≃ Fin k), ∀ o, APFTarget.Near ε (backOf M.N M.L (M.E o)) (Es (σ o)) := by
    intro k Es hp h1 ε hε
    obtain ⟨N, L, E, hN, hL, all, h⟩ := every_measurement_is_approached eps heps T hT k Es (fun o => (pos_iff _).1 (hp o).1) h1 ε hε
    exact ⟨⟨k, N, L, E, hN, hL, all⟩, Equiv.refl _, fun o => near_of (h o)⟩
  refine ⟨sound eps heps T hT, every_change_is_a_channel eps heps T hT, ⟨?_, ?_, meas⟩, ?_⟩
  · intro A hA ε hε
    change Matrix (Fin n) (Fin n) ℂ at A
    obtain ⟨M, σ, h⟩ := meas 2 ![A, 1 - A] (fun i => by
      fin_cases i
      · exact hA
      · refine ⟨hA.2, ?_⟩
        show APFTarget.Pos (1 - (1 - A))
        rw [sub_sub_cancel]; exact hA.1) (by simp [Fin.sum_univ_two]) ε hε
    refine ⟨(fragment eps heps T hT).effectOf M (σ.symm 0), ?_⟩
    have := h (σ.symm 0)
    rwa [Equiv.apply_symm_apply] at this
  · intro ρ hρ ε hε
    obtain ⟨F, h⟩ := every_density_is_approached ρ ((pos_iff _).1 hρ.1) hρ.2 ε hε
    exact ⟨F, near_of h⟩
  · intro Q hQ ε hε
    obtain ⟨p, h⟩ := every_channel_is_approached eps heps T hT (r := 1) (fun _ => Q)
      (by rw [Fin.sum_univ_one]; exact hQ) ε hε
    refine ⟨p, fun F => near_of fun a b => ?_⟩
    have := h F a b
    rw [Fin.sum_univ_one] at this
    exact this

end APFBuilder.AddedUp

end

section

namespace APFBuilder.AddedUp

open APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker TensorProduct

variable {m n : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- **11. Item (v).** The two members' questions, asked together, are the tensor products of theirs, and the whole tensor
product is there: the frame between them is unitary. -/
theorem the_two_members_compose (m n : ℕ) : ∃ R : APFTarget.CompositeRep (together eps heps T hT m n), APFTarget.KTensor R :=
  ⟨{ RA := sound eps heps (T m) (hT m), RB := sound eps heps (T n) (hT n), RAB := sound eps heps (T (m * n)) (hT (m * n)),
     V := frame m n, isometry := frame_facts.1,
     product_effects := fun q q' => (backOf_both q.N q.L q'.N q'.L q.E q'.E).trans (frame_facts.2.2 _ _) }, frame_facts.2.1⟩

include heps hT in
/-- **12. On a state of each, the share of both is the product of the shares.** -/
theorem shares_of_each_multiply (q : Question (n := m) eps (T m)) (q' : Question (n := n) eps (T n)) (F : Kept m) (G : Kept n) :
    share eps (T (m * n)) (q.N * q'.N) (q.L * q'.L) (eventOfBoth q.E q'.E) (pairsKept F.1 G.1) =
      share eps (T m) q.N q.L q.E F.1 * share eps (T n) q'.N q'.L q'.E G.1 := by
  have real : ∀ {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℂ}, A.PosSemidef → B.PosSemidef → (A * B).trace.im = 0 := fun {k A B} hA hB => by
    have : star (A * B).trace = (A * B).trace := by rw [← trace_conjTranspose, conjTranspose_mul, hA.1, hB.1, trace_mul_comm]
    have := congrArg Complex.im this
    rw [Complex.star_def, Complex.conj_im] at this; linarith
  rw [(the_share_is_a_trace eps heps (T (m * n)) (hT _) _ _ (Nat.mul_pos q.hN q'.hN) (Nat.mul_pos q.hL q'.hL) _
      ⟨pairsKept F.1 G.1, (a_state_of_each_is_a_state_of_both F G).1⟩).1, (the_share_is_a_trace eps heps (T m) (hT _) _ _ q.hN q.hL _ F).1,
    (the_share_is_a_trace eps heps (T n) (hT _) _ _ q'.hN q'.hL _ G).1, (a_state_of_each_is_a_state_of_both F G).2, backOf_both, both_mul, both_trace,
    Complex.mul_re, real (rho_pos _) (backOf_pos _ _ _), zero_mul, sub_zero]

end APFBuilder.AddedUp

end
