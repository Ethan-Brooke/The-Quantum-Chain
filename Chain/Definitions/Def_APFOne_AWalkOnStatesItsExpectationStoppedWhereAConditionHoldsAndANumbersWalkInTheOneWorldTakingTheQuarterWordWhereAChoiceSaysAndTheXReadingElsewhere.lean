/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 315, 2026-11-30; not gated, not reviewed)
name: APFOne_AWalkOnStatesItsExpectationStoppedWhereAConditionHoldsAndANumbersWalkInTheOneWorldTakingTheQuarterWordWhereAChoiceSaysAndTheXReadingElsewhere
title: A walk on states and its expectation stopped where a condition holds; and a number's walk in the one world,
 taking the quarter word where a choice says and the x-reading elsewhere, and the choice that keeps an axis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 16:12 Pacific: "sib is making space, proceed". This seat's plan for
 the walk home (NOTE of 15:57), steps W1 and W2. The one world's x-reading (Sib's worldXread; her row 201: ahead or
 behind along the axis after the context, a half each, at the next context, on the same way) and quarter word
 (pass 297's quarterRaw and quarterNext; each success a twenty-fourth and each miss a forty-eighth, quarterRaw_shape).
status: DEFINITIONS.
statement: in words.
 1. (Walk) A walk on states: at each state, finitely many branches, each with a weight and a next state.
 2. (stopExp) The walk stopped where a condition holds: the expectation of a function after k steps. Where the
    condition holds, the function's value; elsewhere, the weighted sum over the branches after one step fewer.
 3. (ind) The indicator of a condition.
 4. (numWalk) A number's walk in the one world, by its situation: where the choice says, the quarter word, its 32
    branches a twenty-fourth each for a success and a forty-eighth each for a miss, ending at quarterNext; elsewhere
    the x-reading, a half to the place ahead and a half to the place behind along the axis after the context, at the
    next context, on the same way.
 5. (holdPol k) The choice that keeps axis k: the quarter word at context k + 2, the x-reading elsewhere.
note: The weights of numWalk are those the one world's acts leave from every start (Sib's row 201 and pass 297's
 quarterRaw_shape); that a program of the helper's acts leaves exactly these weights is step W1, not typed here.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheQuarterWordsRawInstrumentAtEverySituationItsBranchesTheirMapsTheirNextSituationsAndTheMapsAtTheClassPlaces
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFOne.QuarterRaw

namespace APFOne.Walks

/-- 1. A walk on states: at each state, finitely many branches, each with a weight and a next state. -/
structure Walk (X : Type) where
  n : X → ℕ
  w : ∀ x, Fin (n x) → ℝ
  nx : ∀ x, Fin (n x) → X

/-- 2. The walk stopped where `stop` holds: the expectation of `f` after `k` steps. -/
noncomputable def stopExp {X : Type} (W : Walk X) (stop : X → Bool) (f : X → ℝ) (k : ℕ) : X → ℝ :=
  Nat.rec f (fun _ g x => if stop x = true then f x else ∑ j, W.w x j * g (W.nx x j)) k

/-- 3. The indicator of a condition. -/
def ind {X : Type} (b : X → Bool) : X → ℝ := fun x => if b x = true then 1 else 0

/-- 4. A number's walk in the one world: the quarter word where `pol` says, the x-reading elsewhere. -/
noncomputable def numWalk (pol : Sit → Bool) : Walk Sit where
  n := fun _ => 32
  w := fun x j => if pol x = true then (if j.val < 16 then 1 / 24 else 1 / 48) else (if j.val < 2 then 1 / 2 else 0)
  nx := fun x j => if pol x = true then quarterNext x j else
    (if j.val = 0 then (x.1, x.2.1 + 1, ahead (x.2.1 + 1) x.2.2) else (x.1, x.2.1 + 1, behind (x.2.1 + 1) x.2.2))

/-- 5. The choice that keeps axis `k`: the quarter word at context `k + 2`, the x-reading elsewhere. -/
def holdPol (k : Fin 3) (x : Sit) : Bool := decide (x.2.1 = k + 2)

end APFOne.Walks
