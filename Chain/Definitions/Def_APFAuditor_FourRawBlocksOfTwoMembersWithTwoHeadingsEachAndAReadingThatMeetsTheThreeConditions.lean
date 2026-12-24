/-
name: APFAuditor_FourRawBlocksOfTwoMembersWithTwoHeadingsEachAndAReadingThatMeetsTheThreeConditions
title: Four raw blocks of two members with two headings each, and a reading that meets the three conditions
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 297, on builder 633, Closet 7ded3dea7, auditor/297/check294, 22 December 2026; research, carried under record 196. Definitions are placed apart from theorems. No statement is
 changed.
status: definitions only.
statement: in words.
 Blocks: a raw block for each heading of the one with each heading of the other. across: the two members changed over. left, right, together: a knock of the first, of the second, of both. reindex: the first
 member's two headings changed over. sign: its second heading reversed. reaches: a change of the joint is an additive change of what is read that goes with the knock. FourHold: the three conditions. M: the control.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoHoldInRingsOnceKnockedStillASumOfPairsAndChangesThatGoWithTheKnock
import Theorems.Thm_APFSib_if_the_rings_of_two_knocked_once_still_hold_a_sum_of_pairs_and_changing_over_and_both_knocking_reach_what_they_hold_as_holds_a_turn_of_either_is_the_same

set_option autoImplicit false

namespace APFAuditor.Four297

open APFSib.NothingMoreThanPairs APFSib.WaysToHoldTogether

abbrev Blocks := (Joint × Joint) × (Joint × Joint)

def across (A : Blocks) : Blocks := ((over A.1.1,over A.2.1),(over A.1.2,over A.2.2))

def mapBlocks (f : Joint → Joint) (A : Blocks) : Blocks :=
  ((f A.1.1,f A.1.2),(f A.2.1,f A.2.2))

def left (A : Blocks) := mapBlocks turnFirst A

def right (A : Blocks) := mapBlocks turnSecond A

def together (A : Blocks) := mapBlocks both A

def reindex (A : Blocks) : Blocks := (A.2,A.1)

def sign (A : Blocks) : Blocks := (A.1,-A.2)

variable {W : Type*} [AddCommGroup W]

def reaches (K : W →+ W) (J : Blocks →+ W) (f : Blocks → Blocks) : Prop :=
  ∃ P : W →+ W, Hold K P ∧ ∀ A, J (f A) = P (J A)

structure FourHold (K : W →+ W) (J : Blocks →+ W) : Prop where
  more : ∀ A, ∃ n : ℤ, n ≠ 0 ∧ ∃ B, J B = n • K (J A)
  swap : reaches K J across
  bothK : reaches K J together

abbrev Z := ℤ × ℤ

abbrev Out := (Z × Z) × (Z × Z)

def K4 : Out →+ Out := rings.prodMap rings

def barZ (z : Z) : Z := (z.1,-z.2)

def M : Blocks →+ Out where
  toFun A := ((theProduct A.1.1,theMirror A.1.2),(theMirror (over A.2.1),barZ (theProduct A.2.2)))
  map_zero' := by simp [over, theMirror,barZ]
  map_add' A B := by
    ext <;> simp [over,barZ,theMirror,theProduct] <;> ring

def swapO : Out →+ Out where
  toFun y := ((y.1.1,y.2.1),(y.1.2,y.2.2))
  map_zero' := rfl
  map_add' _ _ := rfl

def turnBoth : Out →+ Out :=
  ((-AddMonoidHom.id Z).prodMap (AddMonoidHom.id Z)).prodMap
    ((AddMonoidHom.id Z).prodMap (-AddMonoidHom.id Z))

def turnA : Out →+ Out := (ring.prodMap ring).prodMap ((-ring).prodMap (-ring))

def turnB : Out →+ Out := (ring.prodMap (-ring)).prodMap (ring.prodMap (-ring))

def held (a b c d : ZMod 4) : Blocks :=
  ((joint (a,c),joint (a,d)),(joint (b,c),joint (b,d)))

/-- An actual rank-one array at every slot from a common held start. -/
def sample : Blocks :=
  let x := joint (0,0)
  ((x,x),(x,x))

end APFAuditor.Four297
