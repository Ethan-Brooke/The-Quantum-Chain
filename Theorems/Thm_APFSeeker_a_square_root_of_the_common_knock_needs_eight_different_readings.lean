/-
APF Foundation Ledger — private research, Seeker 194
name: APFSeeker_a_square_root_of_the_common_knock_needs_eight_different_readings
title: A square root of the common knock needs eight different readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The four phases of Seeker 193 and the question raised by Sib 491, the mirror taken twice.
status: Proved for the stated private research scope.
statement: No self-map of one four-phase reading squares to the ordinary knock. On two readings the exchange followed by the second knock has exact period eight at every pair. Even a deterministic encoding separating the initial and halfway pair needs eight states. No hardware or billing assumption.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_reflecting_the_served_ring_at_both_ends_reverses_every_finite_number_of_knocks

set_option autoImplicit false

namespace Seeker.Frame194

theorem eightFromHalf {X : Type*} (f : X → X) (x : X)
    (all : f^[8] x = x) (half : f^[4] x ≠ x) :
    Function.Injective (fun i : Fin 8 => f^[i.val] x) := by
  have d : Function.minimalPeriod f x ∣ 8 :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mp all
  have e : ¬ Function.minimalPeriod f x ∣ 4 :=
    fun h => half (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr h)
  have cases8 : ∀ k : Fin 9, k.val ∣ 8 → ¬ k.val ∣ 4 → k.val = 8 := by decide +kernel
  have period : Function.minimalPeriod f x = 8 :=
    cases8 ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 8) d)⟩ d e
  intro i j h
  apply Fin.ext
  have hi : i.val < Function.minimalPeriod f x := by rw [period]; exact i.isLt
  have hj : j.val < Function.minimalPeriod f x := by rw [period]; exact j.isLt
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp h

theorem noSingleRoot : ¬ ∃ R : Fin 4 → Fin 4, ∀ p, R (R p) = p + 1 := by
  rintro ⟨R,h⟩
  have all : R^[8] 0 = 0 := by
    change R (R (R (R (R (R (R (R 0))))))) = 0
    rw [h,h,h,h]
    rfl
  have half : R^[4] 0 ≠ 0 := by
    change R (R (R (R 0))) ≠ 0
    rw [h,h]
    decide +kernel
  have size := Fintype.card_le_of_injective _ (eightFromHalf R 0 all half)
  simp at size

theorem square (a : Fin 4 × Fin 4) :
    (fun x : Fin 4 × Fin 4 => (x.2, x.1 + 1))^[2] a = (a.1 + 1, a.2 + 1) := rfl

theorem eightReturn (a : Fin 4 × Fin 4) :
    (fun x : Fin 4 × Fin 4 => (x.2, x.1 + 1))^[8] a = a := by
  exact (show ∀ b : Fin 4 × Fin 4,
    (fun x : Fin 4 × Fin 4 => (x.2, x.1 + 1))^[8] b = b by decide +kernel) a

theorem eightDistinct (a : Fin 4 × Fin 4) :
    Function.Injective (fun i : Fin 8 =>
      (fun x : Fin 4 × Fin 4 => (x.2, x.1 + 1))^[i.val] a) := by
  apply eightFromHalf _ _ (eightReturn a)
  exact (show ∀ b : Fin 4 × Fin 4,
    (fun x : Fin 4 × Fin 4 => (x.2, x.1 + 1))^[4] b ≠ b by decide +kernel) a

theorem eightLabels {X : Type*} [Fintype X] (code : Fin 4 × Fin 4 → X) (step : X → X)
    (tracks : ∀ x, code (x.2, x.1 + 1) = step (code x))
    (a : Fin 4 × Fin 4) (apart : code (a.1 + 2, a.2 + 2) ≠ code a) :
    8 ≤ Fintype.card X := by
  let m := fun x : Fin 4 × Fin 4 => (x.2, x.1 + 1)
  have track : Function.Semiconj code m step := tracks
  have all : step^[8] (code a) = code a := by
    rw [← track.iterate_right 8 a]
    exact congrArg code (eightReturn a)
  have half : step^[4] (code a) ≠ code a := by
    rw [← track.iterate_right 4 a]
    have move : ∀ x : Fin 4 × Fin 4, m^[4] x = (x.1 + 2, x.2 + 2) := by
      unfold m
      decide +kernel
    rw [move]
    exact apart
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective _ (eightFromHalf step (code a) all half)

end Seeker.Frame194
