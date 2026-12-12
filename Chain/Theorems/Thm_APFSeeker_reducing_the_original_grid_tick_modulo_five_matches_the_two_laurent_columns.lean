/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_reducing_the_original_grid_tick_modulo_five_matches_the_two_laurent_columns
title: The original grid tick reduces coefficient by coefficient to the two Laurent columns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: For each native impulse and every flight length the polynomial coefficients agree with both component residues at every site, so the coefficient of the trace at home agrees with the actual home readings.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheNativeReflectionAndFiniteFieldSymbolOfTheOriginalFlight
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld
open APFOne.TicksBeforePair (site)
namespace Seeker.FlightSymbol

/-- The two integer components of the original relay reduce using the square root two of minus one. -/
theorem relayResidue (v : Num4) :
    hi (relay v) = hi v + 2*lo v ∧ lo (relay v) = hi v - 2*lo v := by
  have e : (4:K) = -1 := by decide
  constructor
  · simp [hi,lo,relay]
    linear_combination (norm := ring) -(v.z:K)*e
  · simp [hi,lo,relay]
    linear_combination (norm := ring) (v.z:K)*e

/-- Left multiplying by the displayed shift matrix executes the native tick on both columns. -/
theorem matrixTick (k : Fin 3) {M : Transfer} {f : Fin 2 → Slice} (agreement : represents M f) :
    represents (tickMatrix k * M) (fun c => tickField k (f c)) := by
  intro c p
  have follows : -(axis k) + xyz p = xyz (behind k p) ∧ axis k + xyz p = xyz (ahead k p) := by
    fin_cases k <;> constructor <;> ext <;> simp [axis,xyz,behind,ahead] <;> omega
  constructor
  · change _ = hi (relay (f c (behind k p)))
    simp [tickMatrix,Matrix.mul_apply,Fin.sum_univ_two,term,follows.1,(agreement c _).1,
      (agreement c _).2,(relayResidue _).1]
  · change _ = lo (relay (f c (ahead k p)))
    simp [tickMatrix,Matrix.mul_apply,Fin.sum_univ_two,term,follows.2,(agreement c _).1,
      (agreement c _).2,(relayResidue _).2,sub_eq_add_neg]

/-- Full agreement holds at every site and every flight length on both independent impulses. -/
theorem matrixFlight (n : ℕ) :
    represents (lapMatrix^n) (fun c => (advance^[n]) (impulse (c≠0))) := by
  induction n with
  | zero =>
    intro c p
    have origin : xyz p = 0 ↔ p=site := by simp [xyz,site,V3.ext_iff,Prod.ext_iff]
    have unit : (1:Laurent) = term 0 1 := rfl
    fin_cases c <;> by_cases e : p=site <;>
      simp [impulse,onlyAt,hi,lo,unit,term,e,origin,show xyz site=0 from rfl]
  | succ n ih =>
    rw [pow_succ']
    simpa only [lapMatrix,Matrix.mul_assoc,Function.iterate_succ_apply',advance] using
      matrixTick 0 (matrixTick 2 (matrixTick 1 ih))

/-- The coefficient at the original home in the trace is the sum of the two native diagonal readings. -/
theorem traceAtHome (n : ℕ) : (Matrix.trace (lapMatrix^n)).coeff 0 =
    hi ((advance^[n]) (impulse false) site) + lo ((advance^[n]) (impulse true) site) := by
  have a := (matrixFlight n 0 site).1
  have b := (matrixFlight n 1 site).2
  change ((lapMatrix^n) 0 0).coeff 0 = hi ((advance^[n]) (impulse false) site) at a
  change ((lapMatrix^n) 1 1).coeff 0 = lo ((advance^[n]) (impulse true) site) at b
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact congrArg₂ (·+·) a b

end Seeker.FlightSymbol
end
