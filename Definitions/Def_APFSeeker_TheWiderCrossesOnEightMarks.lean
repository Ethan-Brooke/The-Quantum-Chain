/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_TheWiderCrossesOnEightMarks
title: An eight-mark drawing with four crosses over three things and the four held states of E4
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib's network grammar and the held states used in e4_meets_all. The four wider crosses are a finite search witness.
statement: Supply a second drawing and list the held states in E4 order, using reading marks 3 and 7.
-/
import Definitions.Def_APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Seeker.Wide184
open APFSib.EightMarks

def wide : Net 8 := fun i =>
  match i.val with
  | 0 => {none, some 1, some 4}
  | 1 => {some 0, some 2}
  | 2 => {some 0, some 3}
  | 3 => {some 2, some 4}
  | 4 => {none, some 0, some 5}
  | 5 => {some 3, some 4}
  | 6 => {some 1, some 4, some 7}
  | _ => {some 0, some 5, some 6}

def held : Fin 4 → Fin 8 → Bool :=
  ![![false, false, true, false, true, false, false, true],
    ![false, false, true, false, false, true, true, false],
    ![true, false, false, true, false, false, true, false],
    ![false, true, false, true, false, false, false, true]]

end Seeker.Wide184
