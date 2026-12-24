/-
name: APFAuditor_TheProductAndTheMirroredProductOnOneBlockWithOneOrder
title: The product and the mirrored product on one block with one order
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 247, 21 December 2026, Closet auditor/247, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 J: the knock of one plane. direct, mirror: the two readings. base, left, right: a pair, and two sums of two.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ABlockOfTwoMembersOverTheRealsAndAScoreThatNoTurnOfEitherMemberMoves
import Theorems.Thm_APFSib_a_score_that_no_turn_of_either_member_moves_is_a_multiple_of_the_products_size_and_one_of_the_mirrors_and_on_sums_hides_which_turned_only_without_the_mirror

set_option autoImplicit false

namespace Auditor247

open APFSib.BlindJoint

/-- Both inputs arrive in exactly the same order, with the identical local knock. -/
def J (x : ℝ × ℝ) : ℝ × ℝ := (-x.2,x.1)

def direct (z : Block) : ℝ × ℝ := (z.a - z.d,z.b + z.c)

def mirror (z : Block) : ℝ × ℝ := (z.a + z.d,z.c - z.b)

def base := raw 1 0 1 0

def left := plus (turn1 base) (turn1 base)

def right := plus (turn1 base) (turn2 base)

end Auditor247
