/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_TheSecondBinaryDrawingOfEightMarks
title: A second drawing of eight crosses over pairs, its four driven states and its half turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: EightMarks networks of marks, row 1527, and the finite wiring search of pass 184.
statement: The drawing has two distinct inputs per mark. The four driven states do not exhaust its fixed points.
-/
import Definitions.Def_APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Seeker.Extra184
open APFSib.EightMarks

/-- The second drawing. Marks zero and three directly observe the input. -/
def other : Net 8 := fun i =>
  match i.val with
  | 0 => {none, some 4}
  | 1 => {some 0, some 7}
  | 2 => {some 3, some 7}
  | 3 => {none, some 6}
  | 4 => {some 0, some 5}
  | 5 => {some 2, some 3}
  | 6 => {some 1, some 3}
  | _ => {some 0, some 2}

/-- The four states on the driven cycle, starting with the input unmarked. -/
def orbit : Fin 4 → Fin 8 → Bool :=
  ![![true, false, true, false, false, false, true, false],
    ![false, true, true, false, true, false, false, false],
    ![false, false, false, true, true, false, false, true],
    ![false, false, false, false, false, true, true, true]]

/-- An involutive renaming of the gates. -/
def switch : Equiv.Perm (Fin 8) where
  toFun := ![3, 5, 7, 0, 6, 1, 4, 2]
  invFun := ![3, 5, 7, 0, 6, 1, 4, 2]
  left_inv := by intro i; revert i; decide
  right_inv := by intro i; revert i; decide

end Seeker.Extra184
