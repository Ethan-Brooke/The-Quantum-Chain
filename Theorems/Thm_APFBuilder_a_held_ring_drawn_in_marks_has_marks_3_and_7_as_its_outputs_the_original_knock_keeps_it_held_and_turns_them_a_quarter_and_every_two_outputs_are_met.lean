/-
name: APFBuilder_a_held_ring_drawn_in_marks_has_marks_3_and_7_as_its_outputs_the_original_knock_keeps_it_held_and_turns_them_a_quarter_and_every_two_outputs_are_met
title: A held ring drawn in marks has marks 3 and 7 as its outputs, the original knock keeps it held and turns them a quarter, and every two outputs are met
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), on the author's "yes" of 22:27 (record 250) and
 Sib 656 to 658; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The original knock is one step of the place's feed-back and four steps of its ring. It keeps a held ring held. Mark 3 becomes the
    opposite of what mark 7 was, and mark 7 becomes what mark 3 was.
 2. So no knock, one, two or three do to the outputs what P2's table says.
 3. Every two outputs are met by some held ring, drawn in marks.
note: Rests on the tree's reading of Spencer-Brown's modulator (pass 204 and after) and on its held states. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_AHeldRingDrawnInMarksItsTwoOutputsAndItsKnock
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_meets_B06s_nine_sentences_holds_every_distinction_of_its_context_and_has_K1s_typed_form_on_its_own_records_at_a_whole_bill_of_two_n_k_epsilon
import Definitions.Def_APFBuilder_TheRebuiltOccupantItsListItsTasksItsRecordsItsSeatAndWhatItCarries

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open LawsOfForm APFPaper1.Continuation APFB06 APFMark.Inside APFMark.Wired

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFSib.HeldRingWorld (Hold Rd which_ring_is_read_against_is_a_name holds_respect_the_common_knock)

theorem the_native_knock (z : MarkRing) : APFPaper5.K1.SideAndRing.held (readsCell (knockIn cellIn z.1)) ∧
    (readsCell (knockIn cellIn z.1)).2 3 = !((readsCell z.1).2 7) ∧
    (readsCell (knockIn cellIn z.1)).2 7 = (readsCell z.1).2 3 := by
  rw [a_knock_given_the_cell_reads_as_the_archives_knock]
  exact APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter _ z.2

theorem outR_knock (z : MarkRing) (b : Bool) : outR (knockR z) b = xor (outR z (!b)) (!b) := by
  obtain ⟨_, h3, h7⟩ := the_native_knock z
  cases b
  · show (readsCell (knockIn cellIn z.1)).2 3 = _
    rw [h3]; simp [outR]
  · show (readsCell (knockIn cellIn z.1)).2 7 = _
    rw [h7]; simp [outR]

theorem outR_knocks (z : MarkRing) (b c x : Bool) :
    outR (knockR^[knocksOf b c] z) x = xor (outR z (xor x b)) (xor c (x && b)) := by
  cases b <;> cases c <;> cases x <;> simp [knocksOf, Function.iterate_succ, outR_knock]

theorem value_normal' (b : Bool) : value (normal b) = b := by cases b <;> rfl

theorem every_two_outputs_are_met (a b : Bool) : ∃ z : MarkRing, outR z false = a ∧ outR z true = b := by
  obtain ⟨s, hs, h3, h7⟩ := APFOccupant.HeldRing.every_pair_of_outputs_is_met a b
  let z : APFMark.Inside.St modulator := (fun _ => Form.blank, fun j => normal (Fin.cons (α := fun _ => Bool) s.1 s.2 j))
  have r : readsCell z = s := by
    refine Prod.ext ?_ (funext fun k => ?_)
    · exact value_normal' _
    · exact value_normal' _
  exact ⟨⟨z, by rw [r]; exact hs⟩, by show (readsCell z).2 3 = a; rw [r]; exact h3, by
    show (readsCell z).2 7 = b; rw [r]; exact h7⟩

end APFBuilder.OccupantRebuilt
