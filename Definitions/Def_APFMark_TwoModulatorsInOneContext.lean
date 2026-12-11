/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TwoModulatorsInOneContext
title: One context with two places, each with a mark that has a cell inside it and a ring of eight cells; the two rings and the two knocks as wires of that one context; and each place's part of a state read as a state of the one-modulator context
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 13:55 Pacific time: "proceed". A direction. No ruling. Target T4 of
 THE ONE PLAN: two modulators in one context.
 CONSULTED FIRST. This seat's pass 204 (the modulator's context and its ring wire, in full), pass 207 (the
 pair of contexts read into the carrier) and pass 209 (one wire after another).
status: SUPPLIED definitions. The context is a choice of this seat: the first place's cells off the list
 are cells 0 to 8 and the second's are cells 9 to 17; neither ring reads a cell of the other place. No
 declared input is consumed.
statement: twoModulators; firstRingWire; secondRingWire; firstCellIn; secondCellIn; knockFirst;
 knockSecond; knockFirstWire; knockSecondWire; firstOf; secondOf.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_OneWireAfterAnother

set_option autoImplicit false
namespace APFMark.Inside

open LawsOfForm

/-- Two places in one context. At each a mark is drawn with one cell inside it: cell 0 off the list for
the first place and cell 9 for the second. Cells 1 to 8 are the first place's ring and cells 10 to 17
the second's. No place reads a ring. -/
def twoModulators : Ctx where
  dims := (1, 17)
  content := fun i => Expr.cross (Expr.var (2 + 9 * i.val))
  free := fun v => by
    cases h0 : v 0 <;> cases h1 : v 1
    · exact ⟨((fun _ => Form.blank, fun _ => marked) : APFMark.Listed.St (1, 17)), fun i => by
        fin_cases i
        · exact h0.symm
        · exact h1.symm⟩
    · exact ⟨((fun _ => Form.blank,
          fun j => if j.val < 9 then marked else Form.blank) : APFMark.Listed.St (1, 17)),
        fun i => by
          fin_cases i
          · exact h0.symm
          · exact h1.symm⟩
    · exact ⟨((fun _ => Form.blank,
          fun j => if j.val < 9 then Form.blank else marked) : APFMark.Listed.St (1, 17)),
        fun i => by
          fin_cases i
          · exact h0.symm
          · exact h1.symm⟩
    · exact ⟨((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Listed.St (1, 17)), fun i => by
        fin_cases i
        · exact h0.symm
        · exact h1.symm⟩

/-- One step of the first place's ring as a wire of the context of two: line for line the ring wire of
the one-modulator context, with every cell of the second place redrawn as it is. -/
def firstRingWire (a : Expr) : Wire (1, 17) :=
  (fun k => .var k.val, fun j =>
    match j.val with
    | 1 => .cross (.beside a (.var 10))
    | 2 => .cross (.beside (.var 3) (.var 5))
    | 3 => .cross (.beside (.var 3) (.var 6))
    | 4 => .cross (.beside (.var 5) (.var 7))
    | 5 => .cross (.beside a (.var 9))
    | 6 => .cross (.beside (.var 7) (.var 6))
    | 7 => .cross (.beside (.var 4) (.var 10))
    | 8 => .cross (.beside (.var 9) (.var 8))
    | n => .var (2 + n))

/-- One step of the second place's ring as a wire of the context of two, with every cell of the first
place redrawn as it is. -/
def secondRingWire (a : Expr) : Wire (1, 17) :=
  (fun k => .var k.val, fun j =>
    match j.val with
    | 10 => .cross (.beside a (.var 19))
    | 11 => .cross (.beside (.var 12) (.var 14))
    | 12 => .cross (.beside (.var 12) (.var 15))
    | 13 => .cross (.beside (.var 14) (.var 16))
    | 14 => .cross (.beside a (.var 18))
    | 15 => .cross (.beside (.var 16) (.var 15))
    | 16 => .cross (.beside (.var 13) (.var 19))
    | 17 => .cross (.beside (.var 18) (.var 17))
    | n => .var (2 + n))

/-- The first ring's input taken as the cell inside the first place's mark. -/
def firstCellIn : Expr := .var 2

/-- The second ring's input taken as the cell inside the second place's mark. -/
def secondCellIn : Expr := .var 11

/-- A knock of the first place: one step of its feed-back, then four steps of its ring. -/
def knockFirst (z : St twoModulators) : St twoModulators :=
  (runWire twoModulators.dims (firstRingWire firstCellIn))^[4]
    (runWire twoModulators.dims (feedBack twoModulators 0 0) z)

/-- A knock of the second place: one step of its feed-back, then four steps of its ring. -/
def knockSecond (z : St twoModulators) : St twoModulators :=
  (runWire twoModulators.dims (secondRingWire secondCellIn))^[4]
    (runWire twoModulators.dims (feedBack twoModulators 1 9) z)

/-- The knock of the first place as one wire. -/
def knockFirstWire : Wire twoModulators.dims :=
  thenWire twoModulators.dims (feedBack twoModulators 0 0)
    (thenWire twoModulators.dims (firstRingWire firstCellIn)
      (thenWire twoModulators.dims (firstRingWire firstCellIn)
        (thenWire twoModulators.dims (firstRingWire firstCellIn) (firstRingWire firstCellIn))))

/-- The knock of the second place as one wire. -/
def knockSecondWire : Wire twoModulators.dims :=
  thenWire twoModulators.dims (feedBack twoModulators 1 9)
    (thenWire twoModulators.dims (secondRingWire secondCellIn)
      (thenWire twoModulators.dims (secondRingWire secondCellIn)
        (thenWire twoModulators.dims (secondRingWire secondCellIn)
          (secondRingWire secondCellIn))))

/-- The first place's part of a state, as a state of the one-modulator context: its own cell and its
nine cells off the list. -/
def firstOf (z : APFMark.Listed.St (1, 17)) : St modulator :=
  ((fun _ => z.1 0, fun m => z.2 ⟨m.val, Nat.lt_of_lt_of_le m.isLt (by decide)⟩) :
    APFMark.Listed.St (0, 8))

/-- The second place's part of a state, as a state of the one-modulator context. -/
def secondOf (z : APFMark.Listed.St (1, 17)) : St modulator :=
  ((fun _ => z.1 1, fun m => z.2 ⟨m.val + 9, Nat.add_lt_add_right m.isLt 9⟩) :
    APFMark.Listed.St (0, 8))

end APFMark.Inside
