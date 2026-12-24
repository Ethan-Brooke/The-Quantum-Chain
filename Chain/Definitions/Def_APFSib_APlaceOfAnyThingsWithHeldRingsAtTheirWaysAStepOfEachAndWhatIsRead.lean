/-
name: APFSib_APlaceOfAnyThingsWithHeldRingsAtTheirWaysAStepOfEachAndWhatIsRead
title: A place of any things, with held rings at their ways, a step of each, and what is read
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the proposition in full, and two alike at one place, Closet 70ca4dd93 and 2584c4e32, 23 December 2026, on the author's words to him of 10:31, "i think we need to fully formalize our proposition first",
 and 10:40, "yes"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 knock, num: the knock of one held ring, and its number. Place, IsOf, EachRingIsAWayOfEverything, step: the place, whose a ring is, the premise, and a thing's own step. reads, onesPart, othersPart: the sum at a way of
 the one with a way of the other, and its two factors. ForBoth, alone, both: the ring for both. two, four, ringOf: the tree's headings, entries and rings. together: the rings of everything there.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Definitions.Def_APFAuditor_OneRingsKnockTheNoughtJointAndThePairOfSignsReadAgainstAReferenceRing
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.Proposition

/-- the knock of one held ring -/
def knock (q : Bool × Bool) : Bool × Bool := (!q.2, q.1)

/-- the quarter turn -/
def I : GaussianInt := ⟨0, 1⟩

/-- a held ring's number: how many quarters it has been turned from its first state -/
def num : Bool × Bool → GaussianInt
  | (false, false) => 1
  | (true, false) => I
  | (true, true) => -1
  | (false, true) => -I

/-- A place: its rings, and which way of each thing there each ring is at, if any. -/
structure Place (There : Type) (Way : There → Type) (Ring : Type) where
  at_ : Ring → (t : There) → Option (Way t)

variable {There : Type} {Way : There → Type} {Ring : Type}

/-- the ring is a ring of that thing: it is at one of its ways -/
def Place.IsOf (P : Place There Way Ring) (r : Ring) (t : There) : Prop := (P.at_ r t).isSome

/-- **(E)** each ring at the place is a way of everything that is there -/
def Place.EachRingIsAWayOfEverything (P : Place There Way Ring) : Prop := ∀ r t, P.IsOf r t

/-- **a thing's own step:** every ring that is its own takes one knock, and all else stays (record 247) -/
def Place.step (P : Place There Way Ring) (t : There) (x : Ring → Bool × Bool) : Ring → Bool × Bool :=
  fun r => if (P.at_ r t).isSome then knock (x r) else x r

variable {Two : Fin 2 → Type}

/-- **What is read** at a way of the one with a way of the other: the rings there, side by side. -/
def Place.reads [Fintype Ring] [∀ t, DecidableEq (Two t)] (P : Place (Fin 2) Two Ring) (x : Ring → Bool × Bool) (i : Two 0) (j : Two 1) :
    GaussianInt := ∑ r, if P.at_ r 0 = some i ∧ P.at_ r 1 = some j then num (x r) else 0

/-- the one's part of ring `r`: its number at the one's way, nought at the others -/
def Place.onesPart [∀ t, DecidableEq (Two t)] (P : Place (Fin 2) Two Ring) (x : Ring → Bool × Bool) (r : Ring) (i : Two 0) : GaussianInt :=
  if P.at_ r 0 = some i then num (x r) else 0

/-- the other's part of ring `r` -/
def Place.othersPart [∀ t, DecidableEq (Two t)] (P : Place (Fin 2) Two Ring) (r : Ring) (j : Two 1) : GaussianInt :=
  if P.at_ r 1 = some j then 1 else 0

/-- the ring for both, made from a ring of the one and a ring of the other: a knock of either knocks it, and first with first is first -/
structure ForBoth (F : Bool × Bool → Bool × Bool → Bool × Bool) : Prop where
  one : ∀ a b, F (knock a) b = knock (F a b)
  other : ∀ a b, F a (knock b) = knock (F a b)
  start : F (false, false) (false, false) = (false, false)

/-- one thing alone, with its own rings: its number at each of its ways -/
def alone {W R : Type} [Fintype R] [DecidableEq W] (w : R → W) (x : R → Bool × Bool) (i : W) : GaussianInt := ∑ r, if w r = i then num (x r) else 0

/-- the place of both: one ring for each ring of the one with each ring of the other -/
def both {W : Fin 2 → Type} {R S : Type} (w : R → W 0) (u : S → W 1) : Place (Fin 2) W (R × S) where
  at_ p t := match t with
    | 0 => some (w p.1)
    | 1 => some (u p.2)

open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWays (Joint2 pairOf jquarter)

def two (a : Num4) : Fin 2 → GaussianInt := ![⟨a.r, a.x⟩, ⟨a.y, a.z⟩]

def four (J : Joint2) : Fin 2 → Fin 2 → GaussianInt := ![two J.1, two J.2]

open APFSib.MobiusOccupant.ContextHoldReach (Outs cknock)

open APFAuditor.Home275 (z)

/-- the held ring `r` among a context's outputs -/
def ringOf {n : ℕ} (o : Outs n) (r : Fin n) : Bool × Bool := (o (r, false), o (r, true))

/-- the rings of the place that are of everything there, and no other -/
def Place.together (P : Place There Way Ring) : Place There Way {r // ∀ t, P.IsOf r t} where
  at_ r := P.at_ r.1

end APFSib.Proposition
