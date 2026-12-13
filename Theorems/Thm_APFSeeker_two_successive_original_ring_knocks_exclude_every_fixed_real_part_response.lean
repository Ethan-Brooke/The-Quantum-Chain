/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 133
name: APFSeeker_two_successive_original_ring_knocks_exclude_every_fixed_real_part_response
title: Two native ring knocks exclude a fixed real-part response
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 133. Seeker 132. Paper 24 Supplement v1.5.
statement: The two actual nonzero quarter-turn responses exclude each fixed real-part-times-coefficient map.
-/
import Definitions.Def_APFSeeker_TheCountedReadingOfOneOriginalReceiverRing

set_option autoImplicit false

open APFPaper5.K1.SideAndRing (held)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89)
open Seeker.Contact (Memory)
open Seeker.Knock132 (afterMem)

namespace Seeker.TurnReading133

/-- No real-part-times-a map agrees with multiplication by i at two
successive points of the nonzero quarter-turn orbit. -/
theorem twoTurnsExcludeRealPart (z : ℂ) (hz : z ≠ 0) :
    ¬ ∃ a : ℂ, (z.re : ℂ) * a = Complex.I * z ∧
        ((Complex.I * z).re : ℂ) * a = Complex.I * (Complex.I * z) := by
  rintro ⟨a, h, g⟩
  have h₁ : z.re * a.re = -z.im := by
    simpa [Complex.mul_re] using congrArg Complex.re h
  have h₂ : (-z.im) * a.re = -z.re := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.re g
  have e : z.im ^ 2 + z.re ^ 2 = 0 := by
    linear_combination z.im * h₁ + z.re * h₂
  apply hz
  apply Complex.ext
  · simp only [Complex.zero_re]
    nlinarith [sq_nonneg z.im, sq_nonneg z.re]
  · simp only [Complex.zero_im]
    nlinarith [sq_nonneg z.im, sq_nonneg z.re]

/-- Two successive native knocks of the selected ring refute the fixed
real-part alternative on the actual singleton-family readings. -/
theorem noRealPartTwoKnocks (k : Fin 2) (m : Memory)
    (h : ∀ j, held (context89 m j)) :
    ¬ ∃ a : ℂ, ((reading k m).re : ℂ) * a = reading k (afterMem k m) ∧
        ((reading k (afterMem k m)).re : ℂ) * a =
          reading k (afterMem k (afterMem k m)) := by
  have h₁ : reading k (afterMem k m) = Complex.I * reading k m :=
    (Knock132.coordinates k m (h k)).1
  have h₂ : reading k (afterMem k (afterMem k m)) =
      Complex.I * reading k (afterMem k m) :=
    (Knock132.coordinates k (afterMem k m) (Knock132.heldAfter k m h k)).1
  rw [h₂, h₁]
  exact twoTurnsExcludeRealPart _ (Knock132.number_ne_zero k m)


end Seeker.TurnReading133
