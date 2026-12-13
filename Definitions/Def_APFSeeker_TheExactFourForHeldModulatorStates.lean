/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 149
name: APFSeeker_TheExactFourForHeldModulatorStates
title: Exact four in the held modulator states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 149, ExactFour149.lean and its original source and build records.
statement: Mark 0 is the low bit. In mark-index order the four states are 0001110, 1001000, 1010001, 0100101.
-/
import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

namespace Seeker.ExactFour149

abbrev State := Fin 7 → Bool

/-- Sib 424's two-entry seven-mark witness with gate 4 reading mark 0 twice. -/
def step (a : Bool) (s : State) : State := fun i =>
  match i.val with
  | 0 => LawsOfForm.nor2 (s 1) (s 5)
  | 1 => LawsOfForm.nor2 (s 2) (s 3)
  | 2 => LawsOfForm.nor2 a (s 4)
  | 3 => LawsOfForm.nor2 (s 2) (s 6)
  | 4 => LawsOfForm.nor2 (s 0) (s 0)
  | 5 => LawsOfForm.nor2 a (s 0)
  | _ => LawsOfForm.nor2 (s 3) (s 5)

/-- Mark 0 is the low bit. In mark-index order the four states are
0001110, 1001000, 1010001, 0100101. -/
def held (p : Fin 4) (i : Fin 7) : Bool :=
  let mask : Nat := match p.val with
    | 0 => 56
    | 1 => 9
    | 2 => 69
    | _ => 82
  mask.testBit i.val

def input (p : Fin 4) : Bool := decide (p.val % 2 = 1)

end Seeker.ExactFour149
