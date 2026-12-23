/-
name: APFSeeker_an_alternative_agrees_on_all_paid_families_and_all_states_and_keeps_the_ring_word_contexts
title: An alternative agrees on all paid families and all states, and keeps the ring word contexts
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 369, 23 December 2026, P11. Master 891c06447d0d, BASIS 71, and Seeker 367. Closet seeker/369, message 369; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: The alternative is separately continuous and matrix linear. It respects adjoints, both word actions and joint phase, and agrees whenever one end is a finite family.
note: Bears on P11, which stays counted. Rebuilt held rings. Each billed comparison uses its own launch with the preparation included.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_S369_AnAlternativeContinuousReading
import Theorems.Thm_APFSeeker_every_matrix_has_an_account_of_whole_comparison_prices_and_every_entry_has_a_paying_word

set_option autoImplicit false

namespace Seeker.Bill369
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

theorem gap_zero (P : List (Outs n)) : gap (famNum P) = 0 := by
  unfold gap
  apply Finset.sum_eq_zero
  intro i _
  have gz : ∃ a b : ℤ, (famNum P i).re = a ∧ (famNum P i).im = b := by
    induction P with
    | nil => exact ⟨0,0, by simp [famNum]⟩
    | cons t P ih =>
      obtain ⟨a,b,ha,hb⟩ := ih
      have ht : ∃ c d : ℤ, (phases t i).re = c ∧ (phases t i).im = d := by
        cases h : t (i,false) <;> cases k : t (i,true)
        · exact ⟨1,0,by simp [phases,h,k,ph]⟩
        · exact ⟨0,-1,by simp [phases,h,k,ph]⟩
        · exact ⟨0,1,by simp [phases,h,k,ph]⟩
        · exact ⟨-1,0,by simp [phases,h,k,ph]⟩
      obtain ⟨c,d,hc,hd⟩ := ht
      exact ⟨c+a,d+b,by simp [famNum_cons,ha,hb,hc,hd]⟩
  obtain ⟨a,b,ha,hb⟩ := gz
  have key : Complex.normSq (famNum P i) = ((a*a+b*b:ℤ):ℝ) := by
    simp [Complex.normSq_apply,ha,hb]
  rw [key]
  generalize a*a+b*b = z
  apply max_eq_left
  rcases le_or_gt z 0 with h|h
  · have e : (z:ℝ) ≤ 0 := by exact_mod_cast h
    exact mul_nonpos_of_nonpos_of_nonneg e (by linarith)
  · have e : (1:ℝ) ≤ z := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem gap_continuous : Continuous (gap (n := n)) := by
  unfold gap
  apply continuous_finsetSum
  intro i _
  exact continuous_const.max (((Complex.continuous_normSq.comp (continuous_apply i))).mul
    (continuous_const.sub (Complex.continuous_normSq.comp (continuous_apply i))))

theorem rival_continuous (A : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    (Continuous fun x => rival x z A) ∧ (Continuous fun y => rival z y A) := by
  have g := gap_continuous (n := n)
  constructor
  · exact (continuous_const.add ((g.mul continuous_const).mul
      ((g.sub continuous_const).pow 2))).mul (c_left A z)
  · exact (continuous_const.add ((continuous_const.mul g).mul
      ((continuous_const.sub g).pow 2))).mul (c_right A z)

theorem same_diagonal (x : Fin n → ℂ) : rival x x = state x := by
  simp [rival,factor,state]

theorem same_finite (P : List (Outs n)) (z : Fin n → ℂ) :
    rival (famNum P) z = twoEnded (famNum P) z ∧
    rival z (famNum P) = twoEnded z (famNum P) := by
  simp [rival,factor,gap_zero]

theorem swapped (x y : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    rival x y Aᴴ = rival y x A := by
  have h : factor x y = factor y x := by unfold factor; ring
  simp only [rival,LinearMap.smul_apply,h,twoEnded_adjoint]

theorem gap_action (x : Fin n → ℂ) (w : List (RMove n)) :
    gap (ract w *ᵥ x) = gap x := by
  induction w with
  | nil => simp [ract]
  | cons a w ih =>
    rw [ract, ← mulVec_mulVec]
    refine Eq.trans ?_ ih
    generalize ract w *ᵥ x = z
    cases a with
    | knock k =>
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = k <;>
        simp [rmat,APFOccupant.RingWords.D,mulVec_diagonal,h]
    | exch σ =>
      have hx : P σ *ᵥ z = fun i => z (σ i) := by
        funext i
        simp [P,mulVec,dotProduct,ite_mul]
      rw [rmat,hx]
      exact Equiv.sum_comp σ (fun i => max 0 (Complex.normSq (z i) * (1 - Complex.normSq (z i))))

theorem kept_context (x y : Fin n → ℂ) (l r : List (RMove n)) (A : Matrix (Fin n) (Fin n) ℂ) :
    rival x y (ract l * A * ract r) = rival (ract r *ᵥ x) ((ract l)ᴴ *ᵥ y) A := by
  simp only [rival, LinearMap.smul_apply, factor, twoEnded_context,
    the_adjoint_of_a_runs_matrix_is_its_walk_back, gap_action]

theorem common (x y : Fin n → ℂ) :
    rival (Complex.I • x) (Complex.I • y) = rival x y := by
  have h (z : Fin n → ℂ) : gap (Complex.I • z) = gap z := by
    simp [gap]
  ext A
  simp only [rival, LinearMap.smul_apply, factor, h, twoEnded_phase_blind]

variable (m : Made) (δ : NNReal) (C : ℕ → NNReal)
variable (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)
include hC hd
theorem fits (j : Rd n) (P E : List (Outs n)) (w : List (RMove n)) :
    (δ:ℝ) * rival (famNum P) (famNum E) (ract w) = readings m δ C P E w := by
  rw [(same_finite P _).1, table m δ C hC hd j]

end Seeker.Bill369
