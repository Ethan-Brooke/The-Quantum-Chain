/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_the_turn_has_a_way_back_that_keeps_no_record
title: At the place with three marks the turn to the next axis has a way back that keeps no record: two more turns; and there and back the six records and the kind are as they were
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The pull-back seat's Thm_APFPaper5_K3_a_family_of_contexts (pass 131, not
 bundled), read on the build machine for its definitions only: IsRecordFreeWay and IsFamilyOfContexts
 ("every way between two of its contexts that keeps no record has a way back that keeps no record. One
 typed form of the author's ruling of 2026-11-18 16:58 HST; NOT RULED as the form"). Those definitions
 rest on files that are in no bundle and are NOT imported; this file states a plainer fact in this
 seat's own terms. This seat's Thm_APFPaper6_the_eight_kinds_and_the_count_of_held_states.
status: PROVED of a SUPPLIED world. No declared input is consumed. NOT the pull-back seat's typed form of
 a family of contexts: it is said of the turn and its round, not of every word that keeps no record.
consumes_inputs: none.
statement:
 - (three_turns_on_is_where_one_began) the third axis on from an axis is that axis.
 - (a_round_of_the_three_axes_keeps_the_kind) three turns leave the kind as it was.
 - (the_turn_has_a_way_back_that_keeps_no_record) the word of three turns runs from every raw state,
   keeps no record, and leaves a raw state with the same six records and the same kind.
not claimed: the same of every word that keeps no record; the pull-back seat's form. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Theorems.Thm_APFPaper6_the_eight_kinds_and_the_count_of_held_states

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

theorem three_turns_on_is_where_one_began : ∀ j : Fin 3, j + 1 + 1 + 1 = j := by
  decide

/-- Three turns leave the kind as it was. -/
theorem a_round_of_the_three_axes_keeps_the_kind (q : Num4) :
    kindOf (relay (relay (relay q))) = kindOf q := by
  funext i
  obtain ⟨j, s⟩ := i
  rw [the_kind_after_a_turn_is_the_kind_moved_on_one_mark,
    the_kind_after_a_turn_is_the_kind_moved_on_one_mark,
    the_kind_after_a_turn_is_the_kind_moved_on_one_mark, three_turns_on_is_where_one_began]

/-- The turn has a way back that keeps no record: two more turns. The word of three turns runs from
every raw state, keeps no record, and leaves the six records and the kind as they were. -/
theorem the_turn_has_a_way_back_that_keeps_no_record (g : Fin 3) (x : St) :
    ∃ y : St,
      Executes step
        (Word.cons (Fr.cross g) (Word.cons (Fr.cross (g + 1)) (Word.cons (Fr.cross (g + 1 + 1))
          (Word.nil (g + 1 + 1 + 1))))) x y ∧
      keptByFragments (Rec := fun _ => Rc) keptFrag g
        (Word.cons (Fr.cross g) (Word.cons (Fr.cross (g + 1)) (Word.cons (Fr.cross (g + 1 + 1))
          (Word.nil (g + 1 + 1 + 1))))) = ∅ ∧
      keyOf y = keyOf x := by
  refine ⟨(x.1, relay (relay (relay x.2))),
    ⟨_, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, rfl⟩, ?_, ?_⟩
  · simp [keptByFragments, keptFrag, kf]
  · exact Prod.ext rfl (a_round_of_the_three_axes_keeps_the_kind x.2)

end APFPaper6.MarkWorld
