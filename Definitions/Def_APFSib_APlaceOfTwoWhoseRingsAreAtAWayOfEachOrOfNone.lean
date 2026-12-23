/-
name: APFSib_APlaceOfTwoWhoseRingsAreAtAWayOfEachOrOfNone
title: A place of two, whose rings are at a way of each or of none
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from "both are there", Closet c4acdf87d, 23 December 2026, on the author's words to him of 10:05 to 10:14; research, carried under record 196. Definitions are placed apart from theorems. No
 statement is changed.
status: definitions only.
statement: in words.
 Place: for each ring, the way of the first and the way of the second it is at, if any. BothThere, Held, NoOnesAlone: the three conditions. num, reads: a ring's number, and the rings at a pair of ways added. two, four:
 the tree's two headings and four entries. Moving: a place where each step moves each ring so far, with no owner named. sideBySide: a ring for each way of each.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFPaper6_TwoWaysAtAPlace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Definitions.Def_APFSib_WhereARingIsAfterTheStepsOfTwoByWhoseOwnItIs
import Theorems.Thm_APFSib_a_ring_at_a_place_of_two_that_speaks_of_no_one_alone_is_everybodys_or_nobodys_and_everybodys_reads_the_sum_and_the_difference_is_never_among_them

set_option autoImplicit false

namespace APFSib.WhoseRing

open APFSib.Everybodys

variable {m n : ℕ} {Ring : Type}

/-- Whose own each ring at the place is, and at which way of its own. -/
structure Place (m n : ℕ) (Ring : Type) where
  first : Ring → Option (Fin m)
  second : Ring → Option (Fin n)

/-- **Both are there.** Every ring at the place is a way of everything that is there. Two are there. So on every ring each of the two is
at one of its ways. -/
def Place.BothThere (P : Place m n Ring) : Prop := ∀ r, (P.first r).isSome ∧ (P.second r).isSome

/-- the first's own step: what is its own takes one step, and all else stays -/
def Place.step₁ (P : Place m n Ring) (v : Ring → ZMod 4) : Ring → ZMod 4 := fun r => after (P.first r).isSome (P.second r).isSome 1 0 (v r)

/-- the second's own step -/
def Place.step₂ (P : Place m n Ring) (v : Ring → ZMod 4) : Ring → ZMod 4 := fun r => after (P.first r).isSome (P.second r).isSome 0 1 (v r)

/-- every ring at the place is held: some step moves it -/
def Place.Held (P : Place m n Ring) : Prop := ∀ r, ∃ a b, after (P.first r).isSome (P.second r).isSome a b 0 ≠ 0

/-- no ring at the place speaks of one alone -/
def Place.NoOnesAlone (P : Place m n Ring) : Prop := ∀ r, OfNoOneAlone (P.first r).isSome (P.second r).isSome

/-- the number of a ring that has turned `k` quarters -/
def num (k : ZMod 4) : GaussianInt := (⟨0, 1⟩ : GaussianInt) ^ k.val

/-- What is read there: at each pair of ways, the rings at it, side by side (oriented multiplicity). -/
def reads [Fintype Ring] (P : Place m n Ring) (v : Ring → ZMod 4) (i : Fin m) (j : Fin n) : GaussianInt :=
  ∑ r, if P.first r = some i ∧ P.second r = some j then num (v r) else 0

/-- the quarter turn -/
def I : GaussianInt := ⟨0, 1⟩

open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWays (Joint2 pairOf jquarter)

/-- a way's number, on its two headings -/
def two (a : Num4) : Fin 2 → GaussianInt := ![⟨a.r, a.x⟩, ⟨a.y, a.z⟩]

/-- the joint of the tree, at each pair of headings -/
def four (J : Joint2) : Fin 2 → Fin 2 → GaussianInt := ![two J.1, two J.2]

/-- A place where each ring is at a way of each of the two, and in the one's step ring `r` moves `s r` quarters, in the other's `t r`. -/
structure Moving (m n : ℕ) (Ring : Type) where
  at_ : Ring → Fin m × Fin n
  s : Ring → ZMod 4
  t : Ring → ZMod 4

/-- What is read there, at each pair of ways. -/
def Moving.reads [Fintype Ring] (P : Moving m n Ring) (v : Ring → ZMod 4) (i : Fin m) (j : Fin n) : GaussianInt :=
  ∑ r, if P.at_ r = (i, j) then num (v r) else 0

/-- **Either, and not both.** A ring for each way of each, `m + n` of them: every ring is held, on every ring only one of the two is there,
and the two steps differ. -/
def sideBySide (m n : ℕ) : Place m n (Fin m ⊕ Fin n) := ⟨Sum.elim some fun _ => none, Sum.elim (fun _ => none) some⟩

end APFSib.WhoseRing
