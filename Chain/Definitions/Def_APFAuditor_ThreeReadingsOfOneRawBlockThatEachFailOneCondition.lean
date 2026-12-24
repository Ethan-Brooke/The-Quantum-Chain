/-
name: APFAuditor_ThreeReadingsOfOneRawBlockThatEachFailOneCondition
title: Three readings of one raw block that each fail one condition
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 243, 21 December 2026, Closet auditor/243, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. A field name is written as on the tree. No statement is changed.
status: definitions only.
statement: in words.
 partialRead: two entries only. stretch: the second's side part doubled. mirrored: the product with the second mirrored.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AReadingOfOneRawBlockOnWhichATurnActsAndTheTwoTurnsAgree
import Theorems.Thm_APFAuditor_for_a_reading_of_one_raw_block_that_adds_and_reaches_every_number_both_turned_give_a_half_turn_exactly_when_the_firsts_turn_acts_on_it_and_the_two_agree_at_one_pair

set_option autoImplicit false

namespace Auditor.Joint243

open Builder.Orient572 Sib.Orient641

/-- Equal readings alone at the unit pair do not control the fourth entry. -/
def partialRead : Raw →+ Plane :=
  AddMonoidHom.mk' (fun x => (x.1,x.2.1+x.2.2.1)) (by
    rintro ⟨a,b,c,d⟩ ⟨p,q,r,s⟩; simp; ring)

/-- The m=2 example of Auditor 242 in Builder's actual Raw. -/
def stretch : Raw →+ Plane :=
  AddMonoidHom.mk' (fun x => (x.1-2*x.2.2.2,2*x.2.1+x.2.2.1)) (by
    rintro ⟨a,b,c,d⟩ ⟨p,q,r,s⟩; simp; constructor <;> ring)

/-- Both actions exist for the mirror and neither is lost, yet the comparison fails. -/
def mirrored : Raw →+ Plane := AddMonoidHom.mk' conjR (by
  rintro ⟨a,b,c,d⟩ ⟨p,q,r,s⟩; simp [conjR]; constructor <;> ring)

end Auditor.Joint243
