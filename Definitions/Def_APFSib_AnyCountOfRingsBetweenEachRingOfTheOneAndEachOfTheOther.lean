/-
name: APFSib_AnyCountOfRingsBetweenEachRingOfTheOneAndEachOfTheOther
title: Any count of rings between each ring of the one and each of the other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, each with each once (Closet sib/Research/Each_with_each_once_2026-12-23), on the author's "Yes" to him of 11:06, 23 December 2026; research, carried under record 196. Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 read: what is read of the two, for any count. FixedByTheOnesNumber, FixedByTheOthersNumber: the premise. but: all at the first state but one. Between, net, rings, Serves: how many rings stand between two, at each state, their
 number, how many in all, and the premise with "not nought". once, twice: one ring for each pair, and the Auditor's table of 298.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Definitions.Def_APFSib_APlaceOfAnyThingsWithHeldRingsAtTheirWaysAStepOfEachAndWhatIsRead
import Theorems.Thm_APFSib_the_proposition_if_each_ring_at_a_place_of_two_is_a_way_of_everything_there_a_step_of_either_is_one_act_and_what_is_read_is_the_sum_of_its_pairs_and_no_ring_is_left_out

set_option autoImplicit false

namespace APFSib.EachWithEach

open APFSib.Proposition

variable {A B : Type} [Fintype A] [Fintype B]

variable {W : Fin 2 → Type} [∀ t, DecidableEq (W t)]

/-- What is read of the two. `w a b` is the number of what stands between ring `a` of the one and ring `b` of the other: its rings, each
as it was turned at the start, added (D). Each of these turns with either (C). `u`, `v` say at which way each ring is, and `x`, `y` how far
it has turned. -/
def read (w : A → B → GaussianInt) (u : A → W 0) (x : A → Bool × Bool) (v : B → W 1) (y : B → Bool × Bool) (i : W 0) (j : W 1) : GaussianInt :=
  ∑ a, ∑ b, if u a = i ∧ v b = j then w a b * (num (x a) * num (y b)) else 0

/-- **What is read is fixed by the number that the one holds,** whichever of its rings holds it, the other and the wiring held fixed. -/
def FixedByTheOnesNumber (W : Fin 2 → Type) [∀ t, DecidableEq (W t)] (w : A → B → GaussianInt) : Prop :=
  ∀ (u u' : A → W 0) (x x' : A → Bool × Bool) (v : B → W 1) (y : B → Bool × Bool), alone u x = alone u' x' → read w u x v y = read w u' x' v y

/-- the same of the other -/
def FixedByTheOthersNumber (W : Fin 2 → Type) [∀ t, DecidableEq (W t)] (w : A → B → GaussianInt) : Prop :=
  ∀ (u : A → W 0) (x : A → Bool × Bool) (v v' : B → W 1) (y y' : B → Bool × Bool), alone v y = alone v' y' → read w u x v y = read w u x v' y'

/-- all at their first state but one, which is turned right over -/
def but {C : Type} [DecidableEq C] (c : C) : C → Bool × Bool := fun d => if d = c then (true, true) else (false, false)

/-- The rings that stand between ring `a` and ring `b`: how many, at each state they had at the start. -/
abbrev Between (A B : Type) := A → B → Bool × Bool → ℕ

/-- their number -/
def net (k : Between A B) (a : A) (b : B) : GaussianInt := ∑ q, (k a b q : GaussianInt) * num q

/-- how many rings there are in all -/
def rings (k : Between A B) : ℕ := ∑ a, ∑ b, ∑ q, k a b q

/-- what is read is fixed by the two numbers, and is not nought -/
structure Serves (W : Fin 2 → Type) [∀ t, DecidableEq (W t)] (k : Between A B) : Prop where
  one : FixedByTheOnesNumber W (net k)
  other : FixedByTheOthersNumber W (net k)
  live : ∃ a b, net k a b ≠ 0

/-- one ring for each pair, all at the first state -/
def once : Between A B := fun _ _ q => if q = (false, false) then 1 else 0

/-- two rings each, and each ring of the one twice with its fellow and never with the other's other (Auditor 298) -/
def twice : Fin 2 → Fin 2 → GaussianInt := fun a b => if a = b then 2 else 0

end APFSib.EachWithEach
