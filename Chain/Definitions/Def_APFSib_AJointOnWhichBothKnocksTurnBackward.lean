/-
name: APFSib_AJointOnWhichBothKnocksTurnBackward
title: A joint on which both knocks turn backward
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, the packets of 21 December (MSG Sib 641 to 651), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. lift, e0, e1: raw blocks with the first member at one. conjProd: the product read the other way round.
 2. backward: the joint read so, on which each knock turns the plane by the reverse turn.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.Def_APFBuilder_OneRawBlockOfTwoMembersTheTwoKnocksTheTwoReadingsAndAJointOntoOnePlane
import Theorems.Thm_APFBuilder_a_joint_of_one_raw_block_read_onto_one_plane_takes_the_two_knocks_as_one_turn_or_as_opposite_turns_and_is_the_product_or_the_conjugate

set_option autoImplicit false

namespace Sib.Orient641

open Builder.Orient572 Builder.Orient572.Lin

/-- The raw joint of the first member `1` and the second member `v`. -/
def lift (v : Plane) : Raw := (v.1, v.2, 0, 0)

def e0 : Raw := (1, 0, 0, 0)

def e1 : Raw := (0, 1, 0, 0)

/-- The joint read as `conj (a b)`. -/
def conjProd : Raw →+ Plane :=
  AddMonoidHom.mk' (fun x => (x.1 - x.2.2.2, -(x.2.1 + x.2.2.1))) (by
    rintro ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring)

/-- A joint whose two knocks each turn its plane backward, by `-i`. -/
def backward : Joint where
  F := conjProd
  onto := by
    rintro ⟨v1, v2⟩
    exact ⟨(v1, -v2, 0, 0), by simp [conjProd]⟩
  T := turnLin.neg
  V := turnLin.neg
  first := by
    rintro ⟨x0, x1, x2, x3⟩
    simp only [conjProd, AddMonoidHom.mk'_apply, knock1, turnLin, Lin.neg, app_mk, Prod.mk.injEq]
    constructor <;> ring
  second := by
    rintro ⟨x0, x1, x2, x3⟩
    simp only [conjProd, AddMonoidHom.mk'_apply, knock2, turnLin, Lin.neg, app_mk, Prod.mk.injEq]
    constructor <;> ring

end Sib.Orient641
