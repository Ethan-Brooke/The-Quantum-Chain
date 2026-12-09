/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFMark_MarksDrawnAndArrangementsWithAHole
title: The number of marks drawn in an arrangement of Spencer-Brown's marks, an arrangement with one hole, what it makes of an arrangement, and the marks drawn in it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 19:54 Pacific time ("Yes, let’s take that up and then plan
 to return to this with its lessons in hand"), given on the page that session EthanBrooke-01WrrBvt filed
 for this seat (TEE_UP_for_the_builder_seat_a_mark_world_that_meets_the_declared_forms..., 2026-11-25)
 and on that session's note of the same day, section 3 and section 10, which name these two counts and
 ask for them to be typed. Def_LawsOfForm_Arithmetic, the archive's file, carried unchanged at pass 186.
 FOUNDATION_INPUTS is not consumed.
standing: three definitions and one inductive type. They are counts and a shape. THE READINGS THAT GO WITH
 THEM ARE TYPING CHOICES AND ARE NOT RULED, beyond the author's yes of 2026-11-25, 19:44 Pacific, to "is a
 kept record a mark that stays drawn" (the other session's record): that a process is an arrangement
 with a hole, that the records it keeps are the marks drawn in it, and that its bill is epsilon for each.
statement: definitions only, and no claim.
contents: marksDrawn: the number of crosses in an arrangement. Hole: an arrangement with one hole: the
 hole itself; a cross over one; one with an arrangement after it; one with an arrangement before it.
 fill: the arrangement a hole makes of what is put in it. holeMarks: the number of crosses in an
 arrangement with a hole.
-/
import Definitions.Def_LawsOfForm_Arithmetic

set_option autoImplicit false
namespace APFMark

open LawsOfForm

/-- The number of marks drawn in an arrangement. -/
def marksDrawn : Form → Nat
  | .blank => 0
  | .cross a => marksDrawn a + 1
  | .beside a b => marksDrawn a + marksDrawn b

/-- An arrangement with one hole. -/
inductive Hole where
  | here : Hole
  | under : Hole → Hole
  | before : Hole → Form → Hole
  | after : Form → Hole → Hole

/-- The arrangement a hole makes of what is put in it. -/
def fill : Hole → Form → Form
  | .here, a => a
  | .under c, a => .cross (fill c a)
  | .before c b, a => .beside (fill c a) b
  | .after b c, a => .beside b (fill c a)

/-- The number of marks drawn in an arrangement with a hole. -/
def holeMarks : Hole → Nat
  | .here => 0
  | .under c => holeMarks c + 1
  | .before c b => holeMarks c + marksDrawn b
  | .after b c => marksDrawn b + holeMarks c

end APFMark
