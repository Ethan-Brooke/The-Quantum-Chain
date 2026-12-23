/-
name: APFSib_MatricesWithRationalEntriesAndThoseThatAreAnEventsSummedSquaresUpToAScale
title: Matrices with rational entries, and those that are an event's summed squares up to a scale
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem whole on the rebuilt occupant, Closet eeb3f3892, 22 December 2026, on the author's word to him of 16:05, "Let's build closing theorem";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 ratParts: the complex numbers whose two parts are rational. Rational: a matrix of them. Reached: some whole number, squared, times the matrix is an event's summed squares.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFSib_every_density_every_finite_measurement_and_every_channel_is_approached_by_the_fragments_states_questions_and_changes_so_the_far_end_as_ruled_holds

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

/-- The complex numbers whose two parts are rational. -/
def ratParts : Subring ℂ where
  carrier := {z | ∃ p q : ℚ, z.re = p ∧ z.im = q}
  mul_mem' := by
    rintro a b ⟨p, q, h1, h2⟩ ⟨p', q', h3, h4⟩
    exact ⟨p * p' - q * q', p * q' + q * p', by rw [Complex.mul_re, h1, h2, h3, h4]; push_cast; ring, by rw [Complex.mul_im, h1, h2, h3, h4]; push_cast; ring⟩
  one_mem' := ⟨1, 0, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨p, q, h1, h2⟩ ⟨p', q', h3, h4⟩
    exact ⟨p + p', q + q', by rw [Complex.add_re, h1, h3]; push_cast; ring, by rw [Complex.add_im, h2, h4]; push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨p, q, h1, h2⟩
    exact ⟨-p, -q, by rw [Complex.neg_re, h1]; push_cast; ring, by rw [Complex.neg_im, h2]; push_cast; ring⟩

/-- A matrix is rational when each of its entries is. -/
def Rational (M : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, M i j ∈ ratParts

/-- `A` is, over a whole number squared, the summed squares of some event's branches. -/
def Reached (A : Matrix (Fin n) (Fin n) ℂ) : Prop := ∃ c : ℕ, 1 ≤ c ∧ ∃ X : Event n, squares X = ((c : ℂ) ^ 2) • A

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

end APFSib.ClosingOnTheOccupant
