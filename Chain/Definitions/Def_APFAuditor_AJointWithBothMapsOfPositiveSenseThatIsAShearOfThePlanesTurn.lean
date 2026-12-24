/-
name: APFAuditor_AJointWithBothMapsOfPositiveSenseThatIsAShearOfThePlanesTurn
title: A joint with both maps of positive sense that is a shear of the plane's turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 243, 21 December 2026, Closet auditor/243, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. A field name is written as on the tree. No statement is changed.
status: definitions only.
statement: in words.
 positive: that joint.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_ThreeReadingsOfOneRawBlockThatEachFailOneCondition
import Theorems.Thm_APFAuditor_a_turn_acts_on_such_a_reading_by_a_fixed_map_exactly_when_equal_readings_stay_equal_and_each_of_the_conditions_is_needed

set_option autoImplicit false

namespace Auditor.Joint243

open Builder.Orient572 Sib.Orient641

/-- Positive sense relative to the axes can still be a shear of the chart turn. -/
def positive : Joint where
  F := AddMonoidHom.mk' (fun x => (x.1-x.2.2.2+(x.2.1+x.2.2.1),x.2.1+x.2.2.1)) (by
    rintro ⟨a,b,c,d⟩ ⟨p,q,r,s⟩
    simp only [Prod.mk_add_mk,Prod.mk.injEq]
    constructor <;> ring)
  onto := by
    rintro ⟨x,y⟩
    exact ⟨(x-y,y,0,0),by simp⟩
  T := ⟨1,-2,1,-1⟩
  V := ⟨1,-2,1,-1⟩
  first := by
    rintro ⟨a,b,c,d⟩
    simp only [knock1, AddMonoidHom.mk'_apply, Lin.app_mk, Prod.mk.injEq]
    constructor <;> ring
  second := by
    rintro ⟨a,b,c,d⟩
    simp only [knock2, AddMonoidHom.mk'_apply, Lin.app_mk, Prod.mk.injEq]
    constructor <;> ring

end Auditor.Joint243
