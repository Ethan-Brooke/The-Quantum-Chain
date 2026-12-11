/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_record_says_a_side_was_gained_and_not_that_it_is_held_now
title: A worked run at the place with three marks: after a gain on the first mark and a gain on the next, the other side of the first mark can be gained, and then both its records read true; without the gain on the next mark it cannot
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As listed in Def_APFPaper6_MarkAndMaking. The pull-back seat's memo of its pass
 124 (two makings that do not commute), by its title and its typed world only; the memo was not read in
 full. This seat's Thm_APFPaper6_a_mark_and_a_making_at_a_place.
status: PROVED of a SUPPLIED world. No declared input is consumed.
consumes_inputs: none.
statement:
 - (the_other_side_cannot_be_gained_after_a_round_alone) from nothing recorded and a number wholly on the
   first heading: gain the first side of the first mark, go round the three axes, and the other side of
   the first mark cannot be gained.
 - (the_other_side_can_be_gained_after_a_gain_on_the_next_mark) gain the first side of the first mark,
   turn, gain the second side of the next mark, go on round, and the other side of the first mark can be
   gained; the run ends with both records of the first mark reading true, and the record of the next.
 - (a_record_says_a_side_was_gained_and_not_that_it_is_held_now) the two together.
not claimed: how often either side is gained. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Theorems.Thm_APFPaper6_a_mark_and_a_making_at_a_place

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- Gain the first side of the first mark, go round the three axes: the other side of the first mark
cannot be gained. -/
theorem the_other_side_cannot_be_gained_after_a_round_alone :
    ¬ ∃ y : St, Executes step
      (Word.cons (Fr.mk 0 true) (Word.cons (Fr.cross 0) (Word.cons (Fr.cross 1)
        (Word.cons (Fr.cross 2) (Word.cons (Fr.mk 0 false) (Word.nil 0))))))
      (((fun _ => false), (⟨1, 0, 0, 0⟩ : Num4)) : St) y := by
  rintro ⟨y, y1, ⟨_, e1⟩, y2, ⟨_, e2⟩, y3, ⟨_, e3⟩, y4, ⟨_, e4⟩, y5, ⟨h5, _⟩, _⟩
  rw [e4, e3, e2, e1] at h5
  have h : SideOpen false (relay (relay (relay (partOn true (⟨1, 0, 0, 0⟩ : Num4))))) := h5
  simp [SideOpen, relay, partOn] at h

/-- Gain the first side of the first mark, turn, gain the second side of the next mark, go on round:
the other side of the first mark can be gained, and the run ends with both records of the first mark
reading true, and the record of the next. -/
theorem the_other_side_can_be_gained_after_a_gain_on_the_next_mark :
    ∃ y : St, Executes step
      (Word.cons (Fr.mk 0 true) (Word.cons (Fr.cross 0) (Word.cons (Fr.mk 1 false)
        (Word.cons (Fr.cross 1) (Word.cons (Fr.cross 2) (Word.cons (Fr.mk 0 false)
          (Word.nil 0)))))))
      (((fun _ => false), (⟨1, 0, 0, 0⟩ : Num4)) : St) y ∧
      y.1 (0, true) = true ∧ y.1 (0, false) = true ∧ y.1 (1, false) = true := by
  refine ⟨_, ⟨_, ⟨?_, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨?_, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩,
    _, ⟨?_, rfl⟩, rfl⟩, ?_, ?_, ?_⟩
  · show SideOpen true (⟨1, 0, 0, 0⟩ : Num4)
    simp [SideOpen]
  · show SideOpen false (relay (partOn true (⟨1, 0, 0, 0⟩ : Num4)))
    simp [SideOpen, relay, partOn]
  · show SideOpen false (relay (relay (partOn false (relay (partOn true (⟨1, 0, 0, 0⟩ : Num4))))))
    simp [SideOpen, relay, partOn]
  · simp [act, made, Function.update]
  · simp [act, made, Function.update]
  · simp [act, made, Function.update]

/-- A record says a side was gained. It does not say the number is on that side now. -/
theorem a_record_says_a_side_was_gained_and_not_that_it_is_held_now :
    (¬ ∃ y : St, Executes step
      (Word.cons (Fr.mk 0 true) (Word.cons (Fr.cross 0) (Word.cons (Fr.cross 1)
        (Word.cons (Fr.cross 2) (Word.cons (Fr.mk 0 false) (Word.nil 0))))))
      (((fun _ => false), (⟨1, 0, 0, 0⟩ : Num4)) : St) y) ∧
    ∃ y : St, Executes step
      (Word.cons (Fr.mk 0 true) (Word.cons (Fr.cross 0) (Word.cons (Fr.mk 1 false)
        (Word.cons (Fr.cross 1) (Word.cons (Fr.cross 2) (Word.cons (Fr.mk 0 false)
          (Word.nil 0)))))))
      (((fun _ => false), (⟨1, 0, 0, 0⟩ : Num4)) : St) y ∧
      y.1 (0, true) = true ∧ y.1 (0, false) = true ∧ y.1 (1, false) = true :=
  ⟨the_other_side_cannot_be_gained_after_a_round_alone,
    the_other_side_can_be_gained_after_a_gain_on_the_next_mark⟩

end APFPaper6.MarkWorld
