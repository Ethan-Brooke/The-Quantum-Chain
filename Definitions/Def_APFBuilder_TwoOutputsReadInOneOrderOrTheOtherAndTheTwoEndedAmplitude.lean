/-
name: APFBuilder_TwoOutputsReadInOneOrderOrTheOtherAndTheTwoEndedAmplitude
title: Two outputs read in one order or the other, and the two-ended amplitude
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/571 to builder/595 (MSG builder 571 to 595), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. iG: the forward quarter turn. inOrder, swapped: a number read in the one order, and with its two outputs exchanged.
 2. amp: the two-ended amplitude, before its real part is taken.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

set_option autoImplicit false

namespace Builder.FrameWording582

open Matrix

/-- The forward quarter turn. -/
def iG : GaussianInt := ⟨0, 1⟩

/-- One occupant's two outputs, read in the one order and in the other. -/
def inOrder (z : GaussianInt) : GaussianInt := ⟨z.re, z.im⟩

def swapped (z : GaussianInt) : GaussianInt := ⟨z.im, z.re⟩

/-- The two-ended amplitude, before its real part is taken. -/
noncomputable def amp {n : ℕ} (x y : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  star y ⬝ᵥ (M *ᵥ x)

end Builder.FrameWording582
