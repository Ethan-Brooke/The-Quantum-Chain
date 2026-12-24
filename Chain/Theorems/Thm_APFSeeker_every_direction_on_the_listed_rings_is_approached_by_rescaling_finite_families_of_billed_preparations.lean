/-
name: APFSeeker_every_direction_on_the_listed_rings_is_approached_by_rescaling_finite_families_of_billed_preparations
title: Every direction on the listed rings is approached by rescaling finite families of billed preparations
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 369, 23 December 2026, P11. Master 891c06447d0d, BASIS 71, and Seeker 367. Closet seeker/369, message 369; research, carried under record 196. The body is as filed; the title and status lines are the builder's.
status: PROVED (standard axioms or fewer).
statement: A common integer denominator suffices. Finite lists produce a dense set of directions in the space of n complex coordinates.
note: Bears on P11, which stays counted. Rebuilt held rings. Each billed comparison uses its own launch with the preparation included.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258. The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_from_the_same_seat_the_prices_recover_the_numbers_and_fix_the_reading_on_all_three_arguments
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Order.Archimedean

set_option autoImplicit false

namespace Seeker.Bill369
open Seeker.Bill367
open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant
open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld
open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt
open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

variable {n : ℕ}

theorem repeated (k : ℕ) (T : List (Outs n)) :
    ∃ P : List (Outs n), famNum P = (k : ℝ) • famNum T := by
  induction k with
  | zero => exact ⟨[], by simp [famNum]⟩
  | succ k ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨P ++ T, ?_⟩
    rw [Nat.cast_succ, add_smul, one_smul, ← hP]
    simp [famNum]

theorem opposite (T : List (Outs n)) :
    ∃ P : List (Outs n), famNum P = -famNum T := by
  induction T with
  | nil => exact ⟨[], by simp [famNum]⟩
  | cons t T ih =>
    obtain ⟨P,hP⟩ := ih
    have g : phases (fun i => !(t i)) = -phases t := by
      funext i
      cases ha : t (i,false) <;> cases hb : t (i,true) <;>
        simp [phases, ha, hb, ph]
    exact ⟨(fun i => !(t i)) :: P, by rw [famNum_cons, g, hP, famNum_cons, neg_add]⟩

theorem multiple (k : ℤ) (T : List (Outs n)) :
    ∃ P : List (Outs n), famNum P = (k : ℝ) • famNum T := by
  cases k with
  | ofNat a => simpa using repeated a T
  | negSucc a =>
    obtain ⟨P,hP⟩ := repeated (a+1) T
    obtain ⟨Q,hQ⟩ := opposite P
    exact ⟨Q, by rw [hQ, hP, ← neg_smul]; congr 1; simp⟩

/-- A common denominator for a whole list. No division is a physical preparation. -/
theorem directions (j : Rd n) :
    Dense {x : Fin n → ℂ | ∃ k : ℕ, 0 < k ∧ ∃ P : List (Outs n),
      famNum P = (k : ℝ) • x} := by
  let s := {x : Fin n → ℂ | ∃ k : ℕ, 0 < k ∧ ∃ P : List (Outs n),
      famNum P = (k : ℝ) • x}
  have add : ∀ x ∈ s, ∀ y ∈ s, x + y ∈ s := by
    rintro x ⟨a,ha,P,hP⟩ y ⟨b,hb,Q,hQ⟩
    obtain ⟨L,hL⟩ := repeated b P
    obtain ⟨R,hR⟩ := repeated a Q
    refine ⟨a*b, Nat.mul_pos ha hb, L ++ R, ?_⟩
    rw [show famNum (L ++ R) = famNum L + famNum R by simp [famNum],
      hL, hR, hP, hQ, smul_smul, smul_smul, Nat.cast_mul, smul_add, mul_comm (b : ℝ)]
  have rat : ∀ r ∈ Set.range ((↑) : ℚ → ℝ), ∀ x ∈ s, r • x ∈ s := by
    rintro _ ⟨r,rfl⟩ x ⟨a,ha,P,hP⟩
    obtain ⟨Q,hQ⟩ := multiple r.num P
    refine ⟨a*r.den, Nat.mul_pos ha r.den_pos, Q, ?_⟩
    rw [hQ, hP, smul_smul, Nat.cast_mul, smul_smul, Rat.cast_def]
    have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    congr 1
    field_simp
  intro x
  have hx : x ∈ Submodule.span ℝ (Set.range fun i => phases (panel j i)) := by
    rw [spans j]
    trivial
  change x ∈ closure s
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact subset_closure ⟨1, Nat.one_pos, [panel j i], by simp [famNum]⟩
  | zero => exact subset_closure ⟨1, Nat.one_pos, [], by simp [famNum]⟩
  | add x y _ _ hx hy =>
    exact map_mem_closure₂ (f := (· + ·)) (continuous_fst.add continuous_snd) hx hy add
  | smul r x _ hx =>
    exact map_mem_closure₂ (f := fun (a : ℝ) (z : Fin n → ℂ) => a • z)
      (continuous_fst.smul continuous_snd) (Rat.denseRange_cast r) hx rat

end Seeker.Bill369
