/-
APF Foundation Ledger — research row (carried by the builder, 2026-12-21; not gated, not an installed count change)
name: APFSib_AJointOfTwoWaysThatTurnsForwardWithEitherWayAndReadsSumsItsRawJointAndASmallerCarrier
title: A joint of two ways that turns forward with either way and reads sums, its raw joint and a smaller carrier
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet d295cad, 17cd862 and the check of 13:45, 21 December 2026; carried on her yes of MSG 646 §5 and
 the author's "Yes - proceed as advised" of 15:00. The bound name that the gate reserves is renamed V. Definitions and
 theorems stand in separate files; no statement is changed.
status: definitions only.
statement: Supplied definitions: a way as two Gaussian numbers and a joint as four entries; the pair, the unit ways, the
 reading through four values; the two conditions (reads sums; turns forward with either way); the mirror; the master's
 number and joint as Gaussian entries; the raw joint block by block, its fold, and the condition that a joint holds only
 sums of pairs; the reading on any carrier; the joint of the first entry alone; the two 093 rules in arithmetic form.
note: Definitions for the three Sib rows of this pass.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Definitions.Def_APFOccupant_TheRawJointOfTwoTwoHeadingWaysOverTheWholeNumbersItsIntegerFoldOntoThePaper6JointASectionTheTwoWaysKnocksAndTheDeterminant
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.OrzechProperty
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber

set_option autoImplicit false

namespace APFSib.FrameP10

open scoped BigOperators

/-- The Gaussian integers. -/
abbrev G := GaussianInt

/-- The one forward quarter turn. -/
def iG : G := ⟨0, 1⟩

/-- A way: its two Gaussian parts, on the heading with the axis and against it. -/
abbrev Way := Fin 2 → G

/-- A joint of two ways: an entry for each pair of headings. -/
abbrev JointG := Fin 2 → Fin 2 → G

/-- The pair of two ways: entry `(s, t)` is `a s * b t`. -/
def outer (a b : Way) : JointG := fun s t => a s * b t

/-- The unit way on heading `s`. -/
def unitWay (s : Fin 2) : Way := Pi.single s 1

/-- The fixed reading of a joint through four values `V s t`. -/
def readThrough (V : Fin 2 → Fin 2 → JointG) (J : JointG) : JointG := ∑ s, ∑ t, J s t • V s t

/-- (S) The joint reads sums of either way as sums. -/
structure ReadsSums (B : Way → Way → JointG) : Prop where
  left : ∀ a a' b, B (a + a') b = B a b + B a' b
  right : ∀ a b b', B a (b + b') = B a b + B a b'

/-- (F) The frame at the joint: either way's knock turns the joint forward. -/
structure Frame (B : Way → Way → JointG) : Prop where
  first : ∀ a b, B (iG • a) b = iG • B a b
  second : ∀ a b, B a (iG • b) = iG • B a b



/-- The mirror reading: the second way conjugated. -/
def mirror (a b : Way) : JointG := fun s t => a s * star (b t)

open APFPaper6.TwoWays APFPaper6.TurnRule3

/-- A way's number as its two Gaussian parts. -/
def toWay (a : Num4) : Way := ![⟨a.r, a.x⟩, ⟨a.y, a.z⟩]

/-- A joint of the master as four Gaussian entries. -/
def toJoint (J : Joint2) : JointG := ![![⟨J.1.r, J.1.x⟩, ⟨J.1.y, J.1.z⟩], ![⟨J.2.r, J.2.x⟩, ⟨J.2.y, J.2.z⟩]]

end APFSib.FrameP10

namespace APFSib.FrameP10Residue

open APFSib.FrameP10

open scoped BigOperators

/-- One raw block of two Gaussian numbers, as row 557's `rawOf`: (re·re, im·re, re·im, im·im). -/
def rawBlock (z w : G) : ℤ × ℤ × ℤ × ℤ := (z.re * w.re, z.im * w.re, z.re * w.im, z.im * w.im)

/-- The raw joint of two ways, block by block. -/
def rawW (a b : Way) : Fin 2 → Fin 2 → ℤ × ℤ × ℤ × ℤ := fun s t => rawBlock (a s) (b t)

/-- The fixed reading through four values, as a linear map over the Gaussian integers. -/
noncomputable def readLin (V : Fin 2 → Fin 2 → JointG) : JointG →ₗ[G] JointG where
  toFun := readThrough V
  map_add' J K := by
    simp only [readThrough, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c J := by
    simp only [readThrough, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- (O): every joint is a sum of values of the joint at pairs. -/
def HoldsOnlySumsOfPairs (B : Way → Way → JointG) : Prop :=
  ∀ J : JointG, J ∈ AddSubmonoid.closure (Set.range fun p : Way × Way => B p.1 p.2)

/-- The fold of the raw joint, block by block: (a − d) + (b + c)i, as row 557's `fold`. -/
def foldW : (Fin 2 → Fin 2 → ℤ × ℤ × ℤ × ℤ) →+ JointG :=
  AddMonoidHom.mk' (fun R s t => ⟨(R s t).1 - (R s t).2.2.2, (R s t).2.1 + (R s t).2.2.1⟩) (by
    intro R R'
    funext s t
    ext <;> simp <;> ring)

end APFSib.FrameP10Residue

namespace APFSib.FrameCheck

open APFSib.FrameP10 APFSib.FrameP10Residue

open scoped BigOperators

section AnyCarrier

variable {M : Type*} [AddCommGroup M] [Module G M]

/-- The reading of a joint through four values, on any carrier. -/
def through (V : Fin 2 → Fin 2 → M) : JointG →ₗ[G] M where
  toFun J := ∑ s, ∑ t, J s t • V s t
  map_add' J K := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c J := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

end AnyCarrier

/-- The joint that holds only the first entry of the pair. -/
def firstEntry (a b : Way) : G := a 0 * b 0

/-- It is an additive reading of the raw joint. -/
def firstEntryRaw : (Fin 2 → Fin 2 → ℤ × ℤ × ℤ × ℤ) →+ G :=
  AddMonoidHom.mk' (fun R => ⟨(R 0 0).1 - (R 0 0).2.2.2, (R 0 0).2.1 + (R 0 0).2.2.1⟩) (by
    intro R R'; ext <;> simp <;> ring)

/-- Void 093, bare: the service runs iff the amplitudes do not sum to nought. -/
def bare (a b : G) : Prop := a + b ≠ 0

/-- Void 093, with the occupied reference: it runs iff they do not sum to four. -/
def referenced (a b : G) : Prop := a + b ≠ 4

end APFSib.FrameCheck
