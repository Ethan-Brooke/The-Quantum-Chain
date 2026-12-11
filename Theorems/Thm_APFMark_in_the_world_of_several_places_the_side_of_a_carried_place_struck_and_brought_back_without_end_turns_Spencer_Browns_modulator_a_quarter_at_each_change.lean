/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_in_the_world_of_several_places_the_side_of_a_carried_place_struck_and_brought_back_without_end_turns_Spencer_Browns_modulator_a_quarter_at_each_change
title: In the world of several places, the side of a carried place, struck by a crossing and brought back by the protocol without end, when given to Spencer-Brown's modulator as its input turns the two outputs a quarter turn at each change of the side: pass 187's theorem with every one of its hypotheses proved
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:00 Pacific time ("Yes, do that and let’s pull as much of our
 previous work into the world as we can on this pass…"). A direction. No ruling.
 CONSULTED FIRST. Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_and_the_modulator_turns_a_
 quarter_for_each_crossing_of_its_input (pass 187): the theorem used here, proved there on named
 hypotheses. Thm_APFPaper5_K1_put_back_up_to_a_change_the_perturbations_cannot_see_... (pass 189) for
 a ring settled on the marked side. Thm_APFMark_in_the_world_of_several_places_to_hold_a_side_against_
 the_crossing_... (pass 198) for each hypothesis in the world.
status: said of SUPPLIED data: the world of pass 197 with the crossings supplied as the perturbations.
 The modulator here is the archive's, on eight values, and it is GIVEN the side as its input: that the
 side of a carried place is the input of a modulator is supplied and follows from nothing. In that
 setting every hypothesis of pass 187's theorem is proved. Nothing here follows from the declared
 forms.
statement: At every interface, for a protocol that keeps exactly the carried places and for every
 carried place: there is a run from the row marked at the carried places in which a crossing at a
 carried place and the protocol's answer follow one another without end; the side as it reads after
 each crossing and after each answer is an input sequence; and the modulator given that sequence, from
 a ring settled on the marked side, has its two outputs one quarter turn on at each input.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Theorems.Thm_APFPaper5_K1_put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_without_end_and_with_the_ring_in_the_state_the_change_is_both_outputs_turned_over
import Theorems.Thm_APFMark_in_the_world_of_several_places_to_hold_a_side_against_the_crossing_is_to_keep_its_record_the_wave_runs_without_end_at_one_bill_and_a_hop_moves_a_mark_from_one_place_to_another

set_option autoImplicit false
namespace APFMark.Places
open LawsOfForm APFPaper1.Enforce

/-- The side of a carried place, struck and brought back without end, turns the modulator a quarter at
each change. -/
theorem in_the_world_of_several_places_the_side_struck_and_brought_back_turns_the_modulator_a_quarter_at_each_change
    (g : Nat) (H : Finset (Fin (g + 1))) (p : Pr g) (hk : kept g p = H) (i : Fin (g + 1))
    (hi : i ∈ H) :
    ∃ (e : Nat → Row g) (τ : Nat → Row g → Row g) (a : Nat → Bool), e 0 = rowOf g H ∧
      (∀ j, τ j ∈ crossingsAt g H ∧ e (j + 1) = answered g p (τ j) (e j) ∧
        a (2 * j) = reads g (dd g i) (τ j (e j)) ∧
        a (2 * j + 1) = reads g (dd g i) (e (j + 1))) ∧
      ∀ k,
        APFPaper5.K1.drivenTrace eightStep 4 a ![false, false, true, false, false, true, true, false] k 3 =
            ((APFPaper5.K1.quarterOn (3 : Fin 8) 7)^[k]
              ![false, false, true, false, false, true, true, false]) 3 ∧
          APFPaper5.K1.drivenTrace eightStep 4 a ![false, false, true, false, false, true, true, false] k 7 =
            ((APFPaper5.K1.quarterOn (3 : Fin 8) 7)^[k]
              ![false, false, true, false, false, true, true, false]) 7 := by
  have h0 := the_row_marked_at_the_carried_places_is_held g H
  have ed : reads g (dd g i) (rowOf g H) = true := (h0 i).mpr hi
  have hs : eightStep (reads g (dd g i) (rowOf g H))
      ![false, false, true, false, false, true, true, false] =
      ![false, false, true, false, false, true, true, false] := by
    rw [ed]
    exact APFPaper5.K1.the_four_are_held.2.2.1
  have hik : i ∈ kept g p := by
    rw [hk]
    exact hi
  exact
    APFPaper5.K1.a_drawn_distinction_knocked_over_and_brought_back_without_end_turns_the_modulator_a_quarter_each_time
      (crossingsAt g H) (heldAt g H) (reads g (dd g i)) (answered g) (fun q => i ∈ kept g q)
      (pOf g (rowOf g ∅))
      (by rw [the_protocol_of_a_set_of_places_keeps_those_places]; exact Finset.notMem_empty i)
      (fun t x => the_protocol_that_keeps_nothing_changes_no_side g (dd g i) t x)
      (fun x _ q hq => by
        have h :=
          to_hold_a_distinction_at_a_state_against_the_crossings_a_protocol_must_keep_its_record
            g H q (dd g i) (by rw [the_distinction_of_a_place_has_that_place]; exact hi) x hq
        rwa [the_distinction_of_a_place_has_that_place] at h)
      p
      (fun t ht x hx => by
        obtain ⟨k, _, e⟩ := ht
        exact a_protocol_that_keeps_the_record_of_a_carried_place_holds_its_side g H p i hi hik t
          ⟨k, Finset.mem_univ k, e⟩ x hx)
      (fun t ht x hx => by
        obtain ⟨k, hkH, e⟩ := ht
        rw [e]
        exact
          the_answer_of_a_protocol_that_keeps_exactly_the_carried_places_puts_the_held_state_back
            g H p hk k hkH x hx)
      (rowOf g H) h0 4 (Nat.le_refl 4) _ hs

end APFMark.Places
