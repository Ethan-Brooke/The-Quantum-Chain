/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_ASevenMarkNetworkOfCrossesOverTwoThingsThatHalvesWithoutTwins
title: A seven-mark network of crosses over two things that halves, is read by two marks in quarter turns and turns
 one mark at a time, without the twins
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 17:17 Pacific, "add to lean...derive the twins from the calculus..." (a
 direction; not a ruling). Found by this seat's search (search/which_condition.c, mode 0 at seven marks): one of the
 four seven-mark networks of crosses over two things that meet A, B, Q and C.
status: SUPPLIED definitions, of this seat's. What is claimed of them is proved in the theorem file.
statement: in words.
 1. sevenNet: mark 0 holds the input and 4; 1 holds 0 and 6; 2 holds 3 and 6; 3 holds the input and 5; 4 holds 0
    and 5; 5 holds 1 and 3; 6 holds 0 and 2. Every mark is a cross over two different things, as in E4.
 2. sevenHeld: its four held states. The ways its marks read on them are 1, 2, 3, 4, 6, 9 and 12: E4's eight less
    the way 8, the mark marked only at the fourth held state.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. The seven-mark network. -/
def sevenNet : Net 7 := fun i =>
  match i.val with
  | 0 => {none, some 4}
  | 1 => {some 0, some 6}
  | 2 => {some 3, some 6}
  | 3 => {none, some 5}
  | 4 => {some 0, some 5}
  | 5 => {some 1, some 3}
  | _ => {some 0, some 2}

/-- 2. Its four held states. -/
def sevenHeld : Fin 4 → Fin 7 → Bool :=
  ![![true, false, true, false, false, true, false],
    ![false, true, true, false, true, false, false],
    ![false, false, false, true, true, false, true],
    ![false, false, false, false, false, true, true]]

end APFSib.EightMarks
