/-
APF — named hypotheses for Paper 5 obligation K1. DRAFT for author and cold review. Not gated, not released, not
uploaded. Where K-target predicates live (Foundation Ledger or a reference mission) is not ruled; see the note.
name: APFPaper5_K1_OrderedScore
title: The ordered completed score and its boundary-role exchange: the data and the three hypotheses of K1
inputs_revision: 2026-10-04.1 (consumes no declared input)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Technical Supplement v7.33:312-351 (the scalar ledger does not determine the ordered score; remaining
  burden), 353-382 (ordered-score bilinearization theorem), 3038-3041 (obligation K1).
statement: Data: real vector spaces VP (completed preparation classes, linearized and reduced) and VE (completed
  terminal classes); an ordered pairing C on VE x VP; a linear isomorphism theta from VP to VE.
  Hypotheses, each a named predicate and none asserted: IsBilinear C; IsNondegenerate C; Linearizes (the pairing
  reproduces a given score on the classes); FaithfulNonnegDiagonal C theta (the diagonal x |-> C (theta x) x is
  nonnegative and vanishes only at zero). Definitions: the ledger form (symmetric part) and the orientation form
  (alternating part) of the exchanged pairing.
what is NOT here: the construction of VP, VE and C from a score table by linearization and quotient by radicals
  (the archive's finite-pairing modules do this on another vocabulary); separate additivity of the score under
  disjoint coarse-graining; any claim that the diagonal is an admissibility cost.
no structure, no class, no Prop-valued field.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Equiv.Defs

set_option autoImplicit false
namespace APFPaper5.K1

variable {VP VE : Type*} [AddCommGroup VP] [Module ℝ VP] [AddCommGroup VE] [Module ℝ VE]

/-- The ordered pairing is real-bilinear. Stated on a function; no bundled bilinear-map type is imported. -/
def IsBilinear (C : VE → VP → ℝ) : Prop :=
  (∀ e e' p, C (e + e') p = C e p + C e' p) ∧ (∀ (r : ℝ) e p, C (r • e) p = r * C e p) ∧
  (∀ e p p', C e (p + p') = C e p + C e p') ∧ (∀ (r : ℝ) e p, C e (r • p) = r * C e p)

/-- Neither side has a nonzero vector paired to zero with everything (the state after quotienting radicals). -/
def IsNondegenerate (C : VE → VP → ℝ) : Prop :=
  (∀ e, (∀ p, C e p = 0) → e = 0) ∧ (∀ p, (∀ e, C e p = 0) → p = 0)

/-- K1.a, the part that can be typed without constructing the spaces: the pairing reproduces a given ordered score
`s` on the classes of completed terminal tests `E` and completed preparations `P`. -/
def Linearizes {P E : Type*} (s : E → P → ℝ) (prepClass : P → VP) (testClass : E → VE)
    (C : VE → VP → ℝ) : Prop :=
  ∀ e p, C (testClass e) (prepClass p) = s e p

/-- K1.c: the diagonal of the exchanged pairing is nonnegative and faithful. -/
def FaithfulNonnegDiagonal (C : VE → VP → ℝ) (theta : VP ≃ₗ[ℝ] VE) : Prop :=
  (∀ x, 0 ≤ C (theta x) x) ∧ (∀ x, C (theta x) x = 0 → x = 0)

/-- The ledger form: the symmetric part of the exchanged pairing. -/
noncomputable def ledgerForm (C : VE → VP → ℝ) (theta : VP ≃ₗ[ℝ] VE) (x y : VP) : ℝ :=
  (C (theta x) y + C (theta y) x) / 2

/-- The orientation form: the alternating part of the exchanged pairing. -/
noncomputable def orientationForm (C : VE → VP → ℝ) (theta : VP ≃ₗ[ℝ] VE) (x y : VP) : ℝ :=
  (C (theta x) y - C (theta y) x) / 2

end APFPaper5.K1
