/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K3_ContinuityAtResolution
title: The continuity clause as re-read by the author on 2026-11-14: to any fineness, in a large enough region
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's ruling of 2026-11-14 12:47 HST, "Yes, reread as proposed"
 (RULING_continuity_reread_2026-11-14), on the clause adopted on 2026-11-12: "the number in a relation
 ranges over an interval, and a turn that changes it is admissible and loses nothing". Paper 5 Supplement
 v7.33:3559-3564 and 3670-3674 (finite calibration certifies only a declared finite-resolution orbit cover;
 the connectedness/continuum gate is open). FOUNDATION_INPUTS is not consumed.
standing: a NAMED HYPOTHESIS of the K layer in its ADOPTED READING. It is not a declared input.
 Def_APFPaper5_K3_Continuity, the clause as first typed (every real value of an interval is taken), is kept
 as the strong form and is no longer the reading of the clause.
reading: "ranges over an interval" at a fineness: every value from lo to hi is no further than delta from the
 relation number of some state. "A turn that changes it is admissible": from every state an admissible turn
 reaches every value from lo to hi, no further than delta from it. "Loses nothing" is unchanged
 (TurnsLoseNothing). "To any fineness, in a large enough region": for a family of regions numbered by size,
 every fineness is met by every region from some size on.
statement: RangesAtResolution, TurnsReachAtResolution, ContinuityAtResolution, ContinuityToAnyFineness.
-/
import Definitions.Def_APFPaper5_K3_Continuity

set_option autoImplicit false
namespace APFPaper5.K3

universe u

/-- Every value from `lo` to `hi` is no further than `delta` from the relation number of some state. -/
def RangesAtResolution {S : Type u} (rel : S → ℝ) (lo hi delta : ℝ) : Prop :=
  lo < hi ∧ ∀ t : ℝ, lo ≤ t → t ≤ hi → ∃ s : S, |rel s - t| ≤ delta

/-- From every state an admissible turn reaches every value from `lo` to `hi`, to the same fineness. -/
def TurnsReachAtResolution {S : Type u} (rel : S → ℝ) (lo hi delta : ℝ) (Adm : Set (S → S)) : Prop :=
  ∀ s : S, ∀ t : ℝ, lo ≤ t → t ≤ hi → ∃ f ∈ Adm, |rel (f s) - t| ≤ delta

/-- The continuity clause at one fineness. -/
def ContinuityAtResolution {S : Type u} (rel : S → ℝ) (lo hi delta : ℝ) (Adm : Set (S → S)) : Prop :=
  RangesAtResolution rel lo hi delta ∧ TurnsReachAtResolution rel lo hi delta Adm ∧
    TurnsLoseNothing Adm

/-- The continuity clause as re-read on 2026-11-14: to any fineness, in a large enough region. -/
def ContinuityToAnyFineness (R : ℕ → Type u) (rel : (n : ℕ) → R n → ℝ) (lo hi : ℝ)
    (Adm : (n : ℕ) → Set (R n → R n)) : Prop :=
  ∀ delta : ℝ, 0 < delta → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ContinuityAtResolution (rel n) lo hi delta (Adm n)

end APFPaper5.K3
