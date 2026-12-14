/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-14; research for the tree under record 196)
name: APFSib_ASixMarkNetworkAndASevenMarkNetworkOfCrossesOverAtMostTwoThingsEachMeetingABQCWithExactlyFourHeldStates
title: A six-mark network, and a seven-mark network of crosses over at most two things, each with its four held
 states
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 08:10 Pacific: "R1 (a), R2 (b), D1 yes". D1 is the builder's direction of
 07:50: Sib tests what "exactly four held states" gives, by her search (the Auditor's point 165: sevenNet has five
 fixed pairs of input and state). Both networks were found by search (search/sat_exactly_four_held_states.py) and
 are checked in the theorem file. Basis line: built against master 76b2c9b, BASIS 58; bears on the eight-marks
 packet's items 1, 5, 6, 10 and 11 and on D1; no counted end imports it.
status: SUPPLIED definitions; nothing here is an input or a claim.
statement: sixNet, six marks (marks 2 and 4 are crosses over three things, the rest over two), and sixHeld, its
 four held states; sevenTwo, seven marks each a cross over at most two things (mark 5 over one), and sevenTwoHeld,
 its four held states. Marks are numbered from 0; `none` is the input.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace APFSib.EightMarks

/-- 1. The six-mark network. -/
def sixNet : Net 6 := fun i =>
  match i.val with
  | 0 => {some 4, some 5}
  | 1 => {some 3, some 4}
  | 2 => {none, some 4, some 5}
  | 3 => {some 1, some 2}
  | 4 => {none, some 0, some 2}
  | _ => {some 2, some 3}

/-- 1. Its four held states. -/
def sixHeld : Fin 4 → Fin 6 → Bool :=
  ![![true, true, true, false, false, false],
    ![false, true, false, false, false, true],
    ![false, false, false, true, true, false],
    ![true, false, false, true, false, false]]

/-- 2. The seven-mark network of crosses over at most two things. -/
def sevenTwo : Net 7 := fun i =>
  match i.val with
  | 0 => {some 2, some 4}
  | 1 => {some 2, some 6}
  | 2 => {none, some 0}
  | 3 => {none, some 5}
  | 4 => {some 3, some 6}
  | 5 => {some 0}
  | _ => {some 1, some 3}

/-- 2. Its four held states. -/
def sevenTwoHeld : Fin 4 → Fin 7 → Bool :=
  ![![true, true, false, true, false, false, false],
    ![false, true, false, false, true, true, false],
    ![false, false, true, false, false, true, true],
    ![true, false, false, false, false, false, true]]

end APFSib.EightMarks
