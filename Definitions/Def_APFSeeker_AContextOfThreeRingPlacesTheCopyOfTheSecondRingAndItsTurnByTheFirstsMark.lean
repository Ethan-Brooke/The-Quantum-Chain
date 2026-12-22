/-
name: APFSeeker_AContextOfThreeRingPlacesTheCopyOfTheSecondRingAndItsTurnByTheFirstsMark
title: A context of three ring places, the copy of the second ring, and its turn by the first's mark
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker (354), Closet branch seeker/354-intake-20261221, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. three: three listed places with nine cells each. sources, third: the first two rings, and the third.
 2. copy, turn: the two wires. copied, finish: what they leave.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheWireByWhichTheFirstsMarkTurnsTheSecondRingOverAndOneMomentOfTheTwo
import Theorems.Thm_APFBuilder_one_wire_of_the_original_two_modulator_context_turns_the_second_ring_over_just_when_the_firsts_mark_is_drawn_and_keeps_no_record

set_option autoImplicit false

namespace Seeker.Third354

open LawsOfForm APFMark.Inside

open APFPaper5.K1.SideAndRing (held knock)

open Builder.TurnsOver602 (turnedOver)

open APFMark.Words (Fr step keptFrag)

def three : Ctx where
  dims := (2, 26)
  content := fun i => .cross (.var (3 + 9 * i.val))
  free := fun v => by
    refine ⟨((fun _ => Form.blank, fun j =>
      if v ⟨j.val / 9, by omega⟩ then Form.blank else marked) : APFMark.Listed.St (2, 26)), ?_⟩
    intro i
    have h (b : Bool) : (false || !(value (if b then Form.blank else marked))) = b := by
      cases b <;> rfl
    fin_cases i <;> exact h _

abbrev State := St three

def sources (s : State) : St twoModulators :=
  (fun i => s.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by decide)⟩, fun j => s.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by decide)⟩)

def third (s : State) : St modulator :=
  (fun _ => s.1 2, fun j => s.2 ⟨j.val + 18, Nat.add_lt_add_right j.isLt 18⟩)

/-- Copy the whole second ring into place three, overwriting that place. -/
def copy : Wire three.dims :=
  (fun i => .var (if i.val = 2 then 1 else i.val),
   fun j => .var (3 + if j.val < 18 then j.val else j.val - 9))

/-- Address the target of Builder 602 at the copy. Its drive is now variable 21. -/
def atCopy (k : ℕ) : Expr :=
  if k = 0 ∨ k = 4 then Builder.TurnsOver602.both (.var 7) (.cross (.var 21))
  else if k = 1 ∨ k = 5 then Builder.TurnsOver602.both (.var 7) (.var 21)
  else .var 7

def turn : Wire three.dims :=
  (fun i => .var i.val, fun j => if 19 ≤ j.val then
    Fiber220.toggle (atCopy (j.val - 19)) (.var (3 + j.val)) else .var (3 + j.val))

def copied (s : State) := runWire three.dims copy s

def finish (s : State) := runWire three.dims turn (copied s)

end Seeker.Third354
