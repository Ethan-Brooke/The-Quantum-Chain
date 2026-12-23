/-
name: APFSEO_TheTwoChannelsOfTheStripAndALinearStepThatTakenTwiceIsTheExchange
title: The two channels of the strip and a linear step that taken twice is the exchange
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does a Mobius flip force a superposition?" (Closet apf-seo/mobius-superposition-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Ket, Op, ket0, ket1, weight, Balanced, OnAxis, Reach, tick, exchange, Half, mix, r, halfRound, halfFlip. The strip itself is the tree's StripForm. The rest is a pair of complex numbers, and maps on it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.Def_APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether

set_option autoImplicit false

namespace MobiusStudy

open APFOccupant.StripForm

open Complex

open scoped ComplexConjugate

abbrev Ket := ℂ × ℂ

abbrev Op := Ket →ₗ[ℂ] Ket

def ket0 : Ket := (1, 0)

def ket1 : Ket := (0, 1)

def weight (v : Ket) : ℝ := normSq v.1 + normSq v.2

def Balanced (v : Ket) : Prop := normSq v.1 = 1 / 2 ∧ normSq v.2 = 1 / 2

def OnAxis (v : Ket) : Prop := v.1 = 0 ∨ v.2 = 0

/-- Only the existing operations, composed finitely. No formal addition rule
    for arbitrary alternatives is included in this reachability relation. -/
inductive Reach (v : Ket) : Ket → Prop where
  | initial : Reach v v
  | swap {w} : Reach v w → Reach v (reenter w)
  | cross {w} : Reach v w → Reach v (crossOne w)
  | forward {w} : Reach v w → Reach v (APFOccupant.StripForm.round w)
  | backward {w} : Reach v w → Reach v (roundBack w)

/-- There is a classical two-substep realization with one hidden clock bit. -/
def tick (p : Bool × Bool) : Bool × Bool :=
  (if p.2 then !p.1 else p.1, !p.2)

/-- A family of exchange maps. Phase +1 is S1, phase -1 is S2. -/
def exchange (s : ℂ) (v : Ket) : Ket := (s * v.2, v.1)

def Half (s : ℂ) (Uo : Op) : Prop := ∀ v : Ket, Uo (Uo v) = exchange s v

/-- Explicit linear combinations of the identity and the exchange. This is an
    added linear construction, not a word in the raw operations. -/
def mix (s a b : ℂ) : Op where
  toFun v := (a * v.1 + s * b * v.2, b * v.1 + a * v.2)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' r x := by apply Prod.ext <;> simp <;> ring

/-- For the sign-changing APF round, the sum of stay and round, scaled together. -/
noncomputable def r : ℂ := (Real.sqrt (1 / 2) : ℝ)

noncomputable def halfRound : Op := mix (-1) r r

/-- The website's plain flip has a different linear square root. -/
noncomputable def halfFlip : Op := mix 1 ((1 + I) / 2) ((1 - I) / 2)

end MobiusStudy
