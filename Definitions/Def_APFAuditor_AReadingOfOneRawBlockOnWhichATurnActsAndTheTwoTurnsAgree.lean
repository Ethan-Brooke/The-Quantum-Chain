/-
name: APFAuditor_AReadingOfOneRawBlockOnWhichATurnActsAndTheTwoTurnsAgree
title: A reading of one raw block on which a turn acts, and the two turns agree
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 243, 21 December 2026, Closet auditor/243, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. A field name is written as on the tree. No statement is changed.
status: definitions only.
statement: in words.
 Acts: equal readings stay equal after a turn. Shared: the two turns do the same. Half: both turned give a half turn. AtUnit: the two agree at one pair.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Tactic.Abel
import Definitions.Def_APFSib_AJointOnWhichBothKnocksTurnBackward
import Theorems.Thm_APFSib_one_sense_at_the_joint_reads_exactly_the_products_and_leaves_the_hand_open_and_forward_knocks_fix_it

set_option autoImplicit false

namespace Auditor.Joint243

open Builder.Orient572 Sib.Orient641

/-- A turn of the raw argument respects indistinguishability at the joint. -/
def Acts (F : Raw →+ Plane) (k : Raw → Raw) : Prop :=
  ∀ x y, F x = F y → F (k x) = F (k y)

def Shared (F : Raw →+ Plane) : Prop := ∀ x, F (knock1 x) = F (knock2 x)

def Half (F : Raw →+ Plane) : Prop := ∀ x, F (knock1 (knock2 x)) = -F x

def AtUnit (F : Raw →+ Plane) : Prop := F (knock1 e0) = F (knock2 e0)

end Auditor.Joint243
