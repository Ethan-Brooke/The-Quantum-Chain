/-
APF Foundation Ledger — private research, Sib
name: APFSib_TwoMembersOfTwoRingsJoinedByPairsAndSumsOfPairsTheTwoLitJointAndFourSettings
title: Two members of two rings joined by pairs and sums of pairs; the two-lit joint; four settings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (10:28, "then let's find entanglement"). P10 (20 Nov 00:55: "two things hold pairs of their
 two numbers and sums of such pairs, with one quarter turn shared between them, and nothing more"), read ring by ring
 for members that hold two numbers. Seekers 312 and 313 (a member of two rings as a state (z, w) of the two-ring
 fragment). The K2 reading on n rings (`APFSib.K2Readout.state`, the far end's weight, row 2287).
status: definitions only.
statement: Supplied definitions.
 1. J: the joint's rings, labelled by a ring of the first member and a ring of the second.
 2. pair x y: ring (i, j) of the joint holds the product of the first member's ring i and the second's ring j.
 3. pairC x y: the other sheet, the first member's ring times the conjugate of the second's.
 4. jread, lread: the K2 reading x* M x on the joint and on one member (complex; its real part is the weight).
 5. c = (1 + i)/2, and the two-lit joint: c on rings (0,0) and (1,1), nought on the other two.
 6. Four settings with whole and fifth entries: Z, X on the first member; B0 = (3Z + 4X)/5 and B1 = (3Z - 4X)/5
    on the second. chsh v: the real part of the readings of Z(x)B0 + Z(x)B1 + X(x)B0 - X(x)B1.
 7. zv, xv: a member's readings of Z and X in coordinates.
 8. A mixture of pairs: finitely many pairs of members with weights; its reading of a joint effect is the weighted
    sum of the pairs' readings, and mixChsh its score on the four settings.
note: The far end's fragment has no mixed states (Builder 544), so a mixture's reading is defined as the weighted
 sum, which is what any weighting that is additive and scales (Seeker 313) gives. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber

set_option autoImplicit false

namespace APFSib.SumsOfPairs

open Matrix Complex
open scoped Kronecker

/-- 1. The joint's rings: a ring of the first member and a ring of the second. -/
abbrev J := Fin 2 × Fin 2

/-- 2. A pair: ring (i, j) of the joint holds the first member's ring i times the second's ring j. -/
def pair (x y : Fin 2 → ℂ) : J → ℂ := fun p => x p.1 * y p.2

/-- 3. The other sheet: the first member's ring times the conjugate of the second's. -/
def pairC (x y : Fin 2 → ℂ) : J → ℂ := fun p => x p.1 * star (y p.2)

/-- 4. The K2 reading on the joint. -/
def jread (v : J → ℂ) (M : Matrix J J ℂ) : ℂ := star v ⬝ᵥ (M *ᵥ v)

/-- 4. The K2 reading on one member. -/
def lread (x : Fin 2 → ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := star x ⬝ᵥ (A *ᵥ x)

/-- 5. The lit value. -/
noncomputable def c : ℂ := (1 + I) / 2

/-- 5. The two-lit joint: c on rings (0,0) and (1,1), nought on the others. -/
noncomputable def bell : J → ℂ := fun p => if p.1 = p.2 then c else 0

/-- 6. The four settings. -/
def Zm : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def Xm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
noncomputable def B0 : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, 4/5; 4/5, -3/5]
noncomputable def B1 : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, -4/5; -4/5, -3/5]

/-- 6. The CHSH score of a joint on the four settings. -/
noncomputable def chsh (v : J → ℂ) : ℝ :=
  (jread v (Zm ⊗ₖ B0) + jread v (Zm ⊗ₖ B1) + jread v (Xm ⊗ₖ B0) - jread v (Xm ⊗ₖ B1)).re

/-- 7. A member's reading of Z, in coordinates. -/
noncomputable def zv (x : Fin 2 → ℂ) : ℝ := (x 0).re^2 + (x 0).im^2 - (x 1).re^2 - (x 1).im^2

/-- 7. A member's reading of X, in coordinates. -/
noncomputable def xv (x : Fin 2 → ℂ) : ℝ := 2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im)

/-- 8. A mixture of pairs reads a joint effect as the weighted sum of its pairs' readings. -/
noncomputable def mixRead {k : ℕ} (w : Fin k → ℝ) (xs ys : Fin k → Fin 2 → ℂ) (M : Matrix J J ℂ) : ℝ :=
  ∑ i, w i * (jread (pair (xs i) (ys i)) M).re

/-- 8. The CHSH score of a mixture of pairs. -/
noncomputable def mixChsh {k : ℕ} (w : Fin k → ℝ) (xs ys : Fin k → Fin 2 → ℂ) : ℝ :=
  mixRead w xs ys (Zm ⊗ₖ B0) + mixRead w xs ys (Zm ⊗ₖ B1) + mixRead w xs ys (Xm ⊗ₖ B0)
    - mixRead w xs ys (Xm ⊗ₖ B1)

end APFSib.SumsOfPairs
