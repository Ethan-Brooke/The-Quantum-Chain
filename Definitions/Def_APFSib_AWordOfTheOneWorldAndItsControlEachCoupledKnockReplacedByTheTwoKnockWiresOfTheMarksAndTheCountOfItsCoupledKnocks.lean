/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFSib_AWordOfTheOneWorldAndItsControlEachCoupledKnockReplacedByTheTwoKnockWiresOfTheMarksAndTheCountOfItsCoupledKnocks
title: A word of the one world and its control: each coupled knock replaced by the two knock wires of the marks;
 and the count of its coupled knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 20:59 Pacific: "seeker buys, you do it", read as "the Seeker is busy, you do
 it", of Sib 558's question to the Seeker: is there a native word on the served receiver that turns the field at
 one place only. Seeker 224's control (Closet 0ee80ff): the coupled knock beside the same two mark knocks with the
 field left in place.
status: SUPPLIED definitions. Names only; nothing is chosen. The control of a word is the word with every coupled
 knock replaced by the marks' word of the two knock wires (APFOne.knockBothWord, the second place and then the
 first), every other fragment kept.
statement: definitions only, and no claim.
 1. ctrlFrag: a fragment's control: the coupled knock gives the two knock wires; a grid or marks fragment gives
    itself.
 2. control: a word's control, fragment by fragment.
 3. knockOf: one for a coupled knock, nought for any other fragment.
 4. knocks: a word's count of coupled knocks.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld

set_option autoImplicit false

open APFPaper1.Continuation

namespace APFSib.KnockAndControl

open APFOne

/-- 1. A fragment's control: the coupled knock is replaced by the two knock wires of the marks; every other
fragment is itself. -/
def ctrlFrag : {g h : Ctx} → Fr g h → Word Fr g h
  | _, _, .grid b f => Word.cons (Fr.grid b f) (Word.nil _)
  | _, _, .marks a f => Word.cons (Fr.marks a f) (Word.nil _)
  | _, _, .knockBoth a => liftMarks a knockBothWord

/-- 2. A word's control: each fragment replaced by its control. -/
def control : {g h : Ctx} → Word Fr g h → Word Fr g h
  | _, _, Word.nil g => Word.nil g
  | _, _, Word.cons f w => (ctrlFrag f).append (control w)

/-- 3. One for a coupled knock, nought for any other fragment. -/
def knockOf : {g h : Ctx} → Fr g h → ℕ
  | _, _, .grid _ _ => 0
  | _, _, .marks _ _ => 0
  | _, _, .knockBoth _ => 1

/-- 4. A word's count of coupled knocks. -/
def knocks : {g h : Ctx} → Word Fr g h → ℕ
  | _, _, Word.nil _ => 0
  | _, _, Word.cons f w => knockOf f + knocks w

end APFSib.KnockAndControl
