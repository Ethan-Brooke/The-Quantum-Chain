/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_exact_flight_matrix_reads_the_native_home_gain
title: The exact flight matrix reads the original home gain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, the original relay and the original flight reflection.
status: On the supplied original grid and its native impulse response.
statement: At every length the constant term of the power trace is twice the original unscaled Gaussian gain. The flight determinant is the constant eight times i.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_spatial_reflection_identifies_the_two_home_diagonals_of_every_original_flight_power
import Definitions.Def_APFSeeker_TheExactGridTransferAndItsTwoNativeImpulseColumns
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
noncomputable section
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld
open APFOne.TicksBeforePair (site)
open Seeker.FlightSymbol (Place Slice axis xyz advance impulse gain exchange equalDiagonal)

namespace Seeker.Grid118

private theorem relayComplex (v : Num4) :
    upper (relay v) = upper v + Complex.I * lower v ∧
    lower (relay v) = upper v - Complex.I * lower v := by
  constructor <;> apply Complex.ext <;> simp [upper, lower, relay]
  all_goals ring

theorem matrixTick (k : Fin 3) {M : Mat} {f : Fin 2 → Slice} (h : represents M f) :
    represents (tick k * M) (fun c => tickField k (f c)) := by
  intro c p
  have follows : -(axis k) + xyz p = xyz (behind k p) ∧ axis k + xyz p = xyz (ahead k p) := by
    fin_cases k <;> constructor <;> ext <;> simp [axis,xyz,behind,ahead] <;> omega
  constructor
  · change _ = upper (relay (f c (behind k p)))
    simp [tick,Matrix.mul_apply,Fin.sum_univ_two,follows.1,(h c _).1,
      (h c _).2,(relayComplex _).1]
  · change _ = lower (relay (f c (ahead k p)))
    simp [tick,Matrix.mul_apply,Fin.sum_univ_two,follows.2,(h c _).1,
      (h c _).2,(relayComplex _).2,sub_eq_add_neg]

theorem matrixFlight (n : ℕ) :
    represents (lap^n) (fun c => (advance^[n]) (impulse (c≠0))) := by
  induction n with
  | zero =>
    intro c p
    have origin : xyz p = 0 ↔ p=site := by simp [xyz,site,V3.ext_iff,Prod.ext_iff]
    have unit : (1:R) = AddMonoidAlgebra.single 0 1 := rfl
    fin_cases c <;> by_cases e : p=site <;>
      simp [impulse,onlyAt,upper,lower,unit,e,origin,show xyz site=0 from rfl]
  | succ n ih =>
    rw [pow_succ']
    simpa only [lap,Matrix.mul_assoc,Function.iterate_succ_apply',advance] using
      matrixTick 0 (matrixTick 2 (matrixTick 1 ih))

theorem trace_gain (n : ℕ) : (Matrix.trace (lap^n)).coeff 0 =
    2 * (((gain n).1 : ℂ) + ((gain n).2 : ℂ) * Complex.I) := by
  have a := (matrixFlight n 0 site).1
  have b := (matrixFlight n 1 site).2
  change ((lap^n) 0 0).coeff 0 = upper ((advance^[n]) (impulse false) site) at a
  change ((lap^n) 1 1).coeff 0 = lower ((advance^[n]) (impulse true) site) at b
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  rw [a,b,equalDiagonal]
  change upper _ + upper _ = 2 * upper _
  ring

/-- All complex phases and the original unscaled amplitude survive extraction. -/
theorem trace_zero_iff (n : ℕ) :
    (Matrix.trace (lap^n)).coeff 0 = 0 ↔ gain n = (0, 0) := by
  rw [trace_gain]
  constructor
  · intro h
    have z := (mul_eq_zero.mp h).resolve_left (by norm_num)
    apply Prod.ext
    · simpa using congrArg Complex.re z
    · simpa using congrArg Complex.im z
  · intro h
    simp [h]

private theorem quietTick (j : Fin 3) (f : Slice) (q : V3)
    (hm : f (behind j q) = ⟨0,0,0,0⟩) (hp : f (ahead j q) = ⟨0,0,0,0⟩) :
    tickField j f q = ⟨0,0,0,0⟩ := by
  simp [tickField,hm,hp,relay]

/-- One flight changes the first-coordinate parity exactly once. -/
theorem offParity (n : ℕ) (b : Bool) (p : V3) (h : p.x % 2 ≠ (n:ℤ) % 2) :
    ((advance^[n]) (impulse b)) p = ⟨0,0,0,0⟩ := by
  induction n generalizing p with
  | zero =>
    have off : p ≠ site := by
      intro e
      subst p
      exact h rfl
    simp [impulse,onlyAt,off]
  | succ n ih =>
    let f := (advance^[n]) (impulse b)
    have side (s : V3 → Num4) (j : Fin 3) (hj : j = 1 ∨ j = 2)
        (hs : ∀ q : V3, q.x % 2 ≠ (n : ℤ) % 2 → s q = ⟨0,0,0,0⟩)
        (q : V3) (hq : q.x % 2 ≠ (n : ℤ) % 2) :
        tickField j s q = ⟨0,0,0,0⟩ := by
      have hm : (behind j q).x = q.x := by rcases hj with rfl | rfl <;> rfl
      have hp : (ahead j q).x = q.x := by rcases hj with rfl | rfl <;> rfl
      exact quietTick j s q (hs _ (by rwa [hm])) (hs _ (by rwa [hp]))
    have middle := side (tickField 1 f) 2 (Or.inr rfl) (side f 1 (Or.inl rfl) ih)
    have hm : (behind 0 p).x % 2 ≠ (n : ℤ) % 2 := by
      change (p.x-1)%2 ≠ (n:ℤ)%2
      omega
    have hp : (ahead 0 p).x % 2 ≠ (n : ℤ) % 2 := by
      change (p.x+1)%2 ≠ (n:ℤ)%2
      omega
    rw [Function.iterate_succ_apply']
    change tickField 0 (tickField 2 (tickField 1 f)) p = _
    exact quietTick 0 _ p (middle _ hm) (middle _ hp)

theorem odd_gain (n : ℕ) (h : n % 2 = 1) : gain n = (0,0) := by
  have away : site.x % 2 ≠ (n:ℤ) % 2 := by
    change (0:ℤ)%2 ≠ (n:ℤ)%2
    omega
  simp [FlightSymbol.gain,offParity n false site away]

theorem det_tick (k : Fin 3) :
    (tick k).det = AddMonoidAlgebra.single 0 (-2 * Complex.I) := by
  rw [Matrix.det_fin_two]
  change (AddMonoidAlgebra.single (axis k) (1:ℂ) * AddMonoidAlgebra.single (-axis k) (-Complex.I)) -
    AddMonoidAlgebra.single (axis k) Complex.I * AddMonoidAlgebra.single (-axis k) 1 = _
  simp only [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul, mul_one]
  rw [← AddMonoidAlgebra.single_sub]
  congr 1
  ring

theorem det_lap : lap.det = AddMonoidAlgebra.single 0 (8 * Complex.I) := by
  rw [lap, Matrix.det_mul, Matrix.det_mul, det_tick, det_tick, det_tick]
  simp only [AddMonoidAlgebra.single_mul_single, add_zero]
  congr 1
  apply Complex.ext <;> norm_num

end Seeker.Grid118
end
