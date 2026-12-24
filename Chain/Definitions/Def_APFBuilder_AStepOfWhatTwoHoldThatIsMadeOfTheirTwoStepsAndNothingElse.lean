/-
name: APFBuilder_AStepOfWhatTwoHoldThatIsMadeOfTheirTwoStepsAndNothingElse
title: A step of what two hold that is made of their two steps and nothing else
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's word of 07:55, "We can prove this with math: A hold of either of the two is a hold of what they hold."; research, under record 196.
status: definitions only.
statement: in words.
 MadeOfTheirSteps: some whole number of times over, the step of what they hold is whole numbers of times no step, the one's, the other's, and both. Free: what is nought some number of times over is nought.
 ChangeOver: changing the two over is a change of what they hold that goes with its step.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace APFBuilder.OwnStepOfTheTwo

variable {R W : Type*} [AddCommGroup R] [AddCommGroup W]

/-- **What the proof rests on.** The step of what two hold is made of their two steps and nothing else: neither step, the
one's, the other's or both, each some whole number of times. (`n` allows shares.) Which of them, or which way round, is
not said. -/
def MadeOfTheirSteps (a b : R →+ R) (j : R →+ W) (K : W →+ W) : Prop :=
  ∃ n : ℤ, n ≠ 0 ∧ ∃ p q r s : ℤ, ∀ x, n • K (j x) = p • j x + q • j (a x) + r • j (b x) + s • j (a (b x))

/-- nothing is held that some number of times over is nought -/
def Free (W : Type*) [AddCommGroup W] : Prop := ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0

variable {a b : R →+ R} {j : R →+ W} {K : W →+ W}

/-- the two occupants changed over, as a hold of what they hold -/
def ChangeOver (a b : R →+ R) (j : R →+ W) (K : W →+ W) : Prop :=
  ∃ S : R →+ R, (∀ x, S (a x) = b (S x)) ∧ (∀ x, S (b x) = a (S x)) ∧ Function.Surjective S ∧
    ∃ P : W →+ W, (∀ w, P (K w) = K (P w)) ∧ ∀ x, j (S x) = P (j x)

end APFBuilder.OwnStepOfTheTwo
