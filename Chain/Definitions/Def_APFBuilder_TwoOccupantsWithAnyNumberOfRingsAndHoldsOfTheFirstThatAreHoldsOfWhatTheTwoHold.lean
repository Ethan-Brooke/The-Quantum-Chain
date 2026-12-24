/-
name: APFBuilder_TwoOccupantsWithAnyNumberOfRingsAndHoldsOfTheFirstThatAreHoldsOfWhatTheTwoHold
title: Two occupants with any number of rings, and holds of the first that are holds of what the two hold
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on Auditor 297's question whether the rules on file carry the interchange of one occupant's two headings; research, under record 196.
status: definitions only.
statement: in words.
 Blocks: one raw joint for each ring of the one with each ring of the other. across: the two changed over. first, second: all the rings of either knocked once. knockRing, headTurn: the first knocks one ring,
 or turns two headings. put, pairs: one raw joint alone, and the pairs of held rings. IsHoldOf: a change of the joint that is a hold of what they hold. HeldByTwo: the four conditions. rowOver, colOver: one ring of
 the first, or of the second, turned over. products, allRings, mirrors: the product or the mirror of each pair on a ring of its own, and their common knock. asFour, M: Auditor 297's reading.
 rawKnock: a knock on the whole raw joint of two rings each.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.Def_APFAuditor_FourRawBlocksOfTwoMembersWithTwoHeadingsEachAndAReadingThatMeetsTheThreeConditions
import Theorems.Thm_APFAuditor_with_two_headings_on_each_side_the_three_conditions_can_all_be_met_and_the_turns_of_the_two_differ_and_changing_one_members_headings_over_is_what_fails

set_option autoImplicit false

namespace APFBuilder.HoldsOfOne

open APFSib.NothingMoreThanPairs APFSib.WaysToHoldTogether

variable {I : Type*} [DecidableEq I]

/-- one raw joint for each ring of the one with each ring of the other -/
abbrev Blocks (I : Type*) := I → I → Joint

/-- the two occupants changed over -/
def across (A : Blocks I) : Blocks I := fun i j => over (A j i)

/-- every ring of the first knocked once, and every ring of the second -/
def first (A : Blocks I) : Blocks I := fun i j => turnFirst (A i j)

def second (A : Blocks I) : Blocks I := fun i j => turnSecond (A i j)

/-- the first knocks its ring `k` alone -/
def knockRing (k : I) (A : Blocks I) : Blocks I := fun i j => if i = k then turnFirst (A i j) else A i j

/-- the first takes the heading turn of its rings `j` and `k`: ring `j` takes ring `k`'s, turned over, and `k` takes `j`'s -/
def headTurn (j k : I) (A : Blocks I) : Blocks I := fun i l => if i = j then -A k l else if i = k then A j l else A i l

/-- one raw joint at one place, and nought elsewhere -/
def put (i j : I) (X : Joint) : Blocks I := fun a b => if a = i ∧ b = j then X else 0

/-- held rings, by how many knocks each has had, and their pairs -/
def pairs (z w : I → ZMod 4) : Blocks I := fun i j => joint (z i, w j)

section

variable {W : Type*} [AddCommGroup W] {K : W →+ W} {J : Blocks I →+ W}

/-- a change of their joint is a hold of what they hold -/
def IsHoldOf (K : W →+ W) (J : Blocks I →+ W) (f : Blocks I → Blocks I) : Prop :=
  ∃ P : W →+ W, Hold K P ∧ ∀ A, J (f A) = P (J A)

/-- What two occupants hold together, when a hold of the one is a hold of what they hold. No turn of all the rings of
either is named, and no way round. -/
structure HeldByTwo (K : W →+ W) (J : Blocks I →+ W) : Prop where
  /-- their joint's rings knocked once, taken some number of times over, hold a sum of pairs again -/
  nothing_more : ∀ A, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, J B = n • K (J A)
  /-- changing the two over is a hold of what they hold -/
  change_over : IsHoldOf K J across
  /-- the first knocks one ring of its own: a hold of what they hold -/
  ring : ∀ k, IsHoldOf K J (knockRing k)
  /-- the first turns two headings of its own: a hold of what they hold -/
  heading : ∀ j k, j ≠ k → IsHoldOf K J (headTurn j k)

/-- the ring-`k` row of the joint, turned over -/
def rowOver (k : I) (A : Blocks I) : Blocks I := knockRing k (knockRing k A)

/-- the same for the second occupant -/
def colOver (k : I) (A : Blocks I) : Blocks I := across (rowOver k (across A))

end

/-- the product of each pair of rings, on a ring of its own -/
def products : Blocks I →+ (I → I → ℤ × ℤ) where
  toFun A i j := theProduct (A i j)
  map_zero' := by funext i j; exact map_zero theProduct
  map_add' A B := by funext i j; exact map_add theProduct (A i j) (B i j)

/-- every ring of what they hold, knocked once -/
def allRings : (I → I → ℤ × ℤ) →+ (I → I → ℤ × ℤ) where
  toFun w i j := ring (w i j)
  map_zero' := by funext i j; exact map_zero ring
  map_add' a b := by funext i j; exact map_add ring (a i j) (b i j)

/-- the mirror of each pair of rings, on a ring of its own -/
def mirrors : Blocks I →+ (I → I → ℤ × ℤ) where
  toFun A i j := theMirror (A i j)
  map_zero' := by funext i j; exact map_zero theMirror
  map_add' A B := by funext i j; exact map_add theMirror (A i j) (B i j)

/-- Four rings, the four blocks that Auditor 297 writes out, and her reading `M` of them. -/
def asFour : Blocks (Fin 2) →+ APFAuditor.Four297.Blocks where
  toFun A := ((A 0 0, A 0 1), (A 1 0, A 1 1))
  map_zero' := rfl
  map_add' _ _ := rfl

def M : Blocks (Fin 2) →+ APFAuditor.Four297.Out := APFAuditor.Four297.M.comp asFour

/-- A knock on the whole raw joint of two rings each, all sixteen numbers, that goes with changing the two over. -/
def rawKnock : Blocks (Fin 2) →+ Blocks (Fin 2) where
  toFun A := ![![![![-A 0 0 1 1, -A 1 1 0 1], ![-A 1 1 1 0, A 0 0 0 0]], ![![-A 0 1 1 1, -A 0 1 1 0], ![A 0 1 0 1, A 0 1 0 0]]],
    ![![![-A 1 0 1 1, A 1 0 1 0], ![-A 1 0 0 1, A 1 0 0 0]], ![![-A 1 1 1 1, A 0 0 0 1], ![A 0 0 1 0, A 1 1 0 0]]]]
  map_zero' := by funext i j a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp
  map_add' A B := by funext i j a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp <;> ring

end APFBuilder.HoldsOfOne
