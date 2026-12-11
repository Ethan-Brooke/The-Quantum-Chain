/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed,
 not released)
name: APFMark_after_the_turn_to_the_next_axis_which_side_can_be_gained_reads_how_far_apart_the_two_modulators_are_one_knock_alone_is_seen_and_a_knock_of_both_is_not
title: After the turn to the next axis, which side can be gained reads how far apart the two modulators are: a quarter apart one side is shut, three quarters apart the other, at nought and at a half both are open; a knock of both changes nothing; and in the mark world of 2026-11-20 this is a difference in what can follow
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 17:23 Pacific time: "check sibs note - they just started their
 tasks". A direction. No ruling. Sib's implementation plan of 17:16, its work item W3, and its question to
 this seat: "is there already a place in the grid world that reads what a cross term reads?"
consumes_inputs: none. Every statement is about SUPPLIED data: the modulator of the worlds of arrangements,
 the mark world of 2026-11-20, and pass 215's READING of two modulators as the number of a place, with its
 one choice of which value is which sign. Nothing here is derived from the inputs. The clause on use is met
 by fiat in the worlds named. A2's formal fidelity is NOT CERTIFIED and A2 is not used here.
statement: in words.
 1. After the turn to the next axis, the first side is shut exactly when the second modulator's two outputs
    are the first's turned a quarter, and the second side exactly when they are the first's turned three
    quarters.
 2. With the ring settled: against a modulator, the same modulator knocked once shuts the first side after
    the turn and leaves the second open; knocked three times it shuts the second and leaves the first; not
    knocked, or knocked twice, both are open.
 3. A knock of both modulators changes neither.
 4. In the mark world of 2026-11-20: the word "turn to the next axis, then gain the first side" can follow
    two modulators that read alike, and cannot follow once one of them alone is knocked once. So one knock
    alone is seen in what can follow, and a knock of both is not.
what this does NOT say: that the two worlds are one world (the turn to the next axis and the gain are the
 mark world's fragments, taken on the number read; the knock is the worlds of arrangements'); anything
 about how often a side is gained; anything about edge M1b or M2.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
axioms: see axiom_audit_pass216_a_reader_of_a_cross_term_output.txt.
-/
import Theorems.Thm_APFMark_two_modulators_read_as_the_number_of_a_place_of_the_grid_world_a_knock_of_both_is_its_common_turn_and_a_gain_of_a_side_keeps_one_modulator_and_drops_the_other
import Theorems.Thm_APFPaper6_what_is_held_at_a_mark_is_the_records_and_the_kind

set_option autoImplicit false

namespace APFMark.Wired

open LawsOfForm
open APFMark.Inside (knockIn cellIn modulator readsCell signZ numOfTwo)

/-- After the turn to the next axis, the first side is shut exactly when the second modulator's two
outputs are the first's turned a quarter, and the second side exactly when they are the first's turned
three quarters. -/
theorem after_the_turn_to_the_next_axis_a_side_is_shut_exactly_when_the_second_modulator_is_a_quarter_or_three_quarters_from_the_first
    (z1 z2 : St modulator) :
    (¬ APFPaper6.MarkWorld.SideOpen true (APFPaper6.MarkWorld.relay (numOfTwo z1 z2)) ↔
        signZ ((readsCell z2).2 3) = -signZ ((readsCell z1).2 7) ∧
          signZ ((readsCell z2).2 7) = signZ ((readsCell z1).2 3)) ∧
      (¬ APFPaper6.MarkWorld.SideOpen false (APFPaper6.MarkWorld.relay (numOfTwo z1 z2)) ↔
        signZ ((readsCell z2).2 3) = signZ ((readsCell z1).2 7) ∧
          signZ ((readsCell z2).2 7) = -signZ ((readsCell z1).2 3)) := by
  constructor
  · show ¬ (signZ ((readsCell z1).2 3) - signZ ((readsCell z2).2 7) ≠ 0 ∨
        signZ ((readsCell z1).2 7) + signZ ((readsCell z2).2 3) ≠ 0) ↔ _
    constructor
    · intro h
      have h1 : signZ ((readsCell z1).2 3) - signZ ((readsCell z2).2 7) = 0 := by
        by_contra hc
        exact h (Or.inl hc)
      have h2 : signZ ((readsCell z1).2 7) + signZ ((readsCell z2).2 3) = 0 := by
        by_contra hc
        exact h (Or.inr hc)
      constructor <;> omega
    · rintro ⟨h1, h2⟩ hc
      rcases hc with hc | hc <;> omega
  · show ¬ (signZ ((readsCell z1).2 3) + signZ ((readsCell z2).2 7) ≠ 0 ∨
        signZ ((readsCell z1).2 7) - signZ ((readsCell z2).2 3) ≠ 0) ↔ _
    constructor
    · intro h
      have h1 : signZ ((readsCell z1).2 3) + signZ ((readsCell z2).2 7) = 0 := by
        by_contra hc
        exact h (Or.inl hc)
      have h2 : signZ ((readsCell z1).2 7) - signZ ((readsCell z2).2 3) = 0 := by
        by_contra hc
        exact h (Or.inr hc)
      constructor <;> omega
    · rintro ⟨h1, h2⟩ hc
      rcases hc with hc | hc <;> omega

/-- With the ring settled, the two outputs after one, two and three knocks, as whole signs. -/
theorem with_the_ring_settled_the_whole_signs_of_the_two_outputs_after_one_two_and_three_knocks
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    (signZ ((readsCell (knockIn cellIn z)).2 3) = -signZ ((readsCell z).2 7) ∧
        signZ ((readsCell (knockIn cellIn z)).2 7) = signZ ((readsCell z).2 3)) ∧
      (signZ ((readsCell (knockIn cellIn (knockIn cellIn z))).2 3) = -signZ ((readsCell z).2 3) ∧
        signZ ((readsCell (knockIn cellIn (knockIn cellIn z))).2 7) = -signZ ((readsCell z).2 7)) ∧
      (signZ ((readsCell (knockIn cellIn (knockIn cellIn (knockIn cellIn z)))).2 3) =
          signZ ((readsCell z).2 7) ∧
        signZ ((readsCell (knockIn cellIn (knockIn cellIn (knockIn cellIn z)))).2 7) =
          -signZ ((readsCell z).2 3)) := by
  obtain ⟨k1, a3, a7⟩ :=
    APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z hz
  obtain ⟨k2, b3, b7⟩ :=
    APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs _ k1
  obtain ⟨_, c3, c7⟩ :=
    APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs _ k2
  have e1 : signZ ((readsCell (knockIn cellIn z)).2 3) = -signZ ((readsCell z).2 7) := by
    rw [a3, the_whole_sign_of_a_value_turned_over_is_the_whole_sign_reversed]
  have e2 : signZ ((readsCell (knockIn cellIn z)).2 7) = signZ ((readsCell z).2 3) := by
    rw [a7]
  have e3 : signZ ((readsCell (knockIn cellIn (knockIn cellIn z))).2 3) =
      -signZ ((readsCell z).2 3) := by
    rw [b3, the_whole_sign_of_a_value_turned_over_is_the_whole_sign_reversed, e2]
  have e4 : signZ ((readsCell (knockIn cellIn (knockIn cellIn z))).2 7) =
      -signZ ((readsCell z).2 7) := by
    rw [b7, e1]
  have e5 : signZ ((readsCell (knockIn cellIn (knockIn cellIn (knockIn cellIn z)))).2 3) =
      signZ ((readsCell z).2 7) := by
    rw [c3, the_whole_sign_of_a_value_turned_over_is_the_whole_sign_reversed, e4]
    omega
  have e6 : signZ ((readsCell (knockIn cellIn (knockIn cellIn (knockIn cellIn z)))).2 7) =
      -signZ ((readsCell z).2 3) := by
    rw [c7, e3]
  exact ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩⟩

/-- With the ring settled: against a modulator, the same modulator knocked once shuts the first side
after the turn and leaves the second open; knocked three times it shuts the second and leaves the
first; not knocked, or knocked twice, both are open. -/
theorem with_the_ring_settled_after_the_turn_a_quarter_apart_shuts_one_side_three_quarters_the_other_and_nought_or_a_half_neither
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    (¬ APFPaper6.MarkWorld.SideOpen true
          (APFPaper6.MarkWorld.relay (numOfTwo z (knockIn cellIn z))) ∧
        APFPaper6.MarkWorld.SideOpen false
          (APFPaper6.MarkWorld.relay (numOfTwo z (knockIn cellIn z)))) ∧
      (APFPaper6.MarkWorld.SideOpen true
          (APFPaper6.MarkWorld.relay
            (numOfTwo z (knockIn cellIn (knockIn cellIn (knockIn cellIn z))))) ∧
        ¬ APFPaper6.MarkWorld.SideOpen false
          (APFPaper6.MarkWorld.relay
            (numOfTwo z (knockIn cellIn (knockIn cellIn (knockIn cellIn z)))))) ∧
      (APFPaper6.MarkWorld.SideOpen true (APFPaper6.MarkWorld.relay (numOfTwo z z)) ∧
        APFPaper6.MarkWorld.SideOpen false (APFPaper6.MarkWorld.relay (numOfTwo z z))) ∧
      (APFPaper6.MarkWorld.SideOpen true
          (APFPaper6.MarkWorld.relay (numOfTwo z (knockIn cellIn (knockIn cellIn z)))) ∧
        APFPaper6.MarkWorld.SideOpen false
          (APFPaper6.MarkWorld.relay (numOfTwo z (knockIn cellIn (knockIn cellIn z))))) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩⟩ :=
    with_the_ring_settled_the_whole_signs_of_the_two_outputs_after_one_two_and_three_knocks z hz
  have n3 := (a_whole_sign_is_not_nought_and_its_square_is_one ((readsCell z).2 3)).1
  have n7 := (a_whole_sign_is_not_nought_and_its_square_is_one ((readsCell z).2 7)).1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show ¬ (signZ ((readsCell z).2 3) - signZ ((readsCell (knockIn cellIn z)).2 7) ≠ 0 ∨
        signZ ((readsCell z).2 7) + signZ ((readsCell (knockIn cellIn z)).2 3) ≠ 0)
    rw [e1, e2]
    rintro (h | h) <;> omega
  · show signZ ((readsCell z).2 3) + signZ ((readsCell (knockIn cellIn z)).2 7) ≠ 0 ∨
        signZ ((readsCell z).2 7) - signZ ((readsCell (knockIn cellIn z)).2 3) ≠ 0
    rw [e1, e2]
    left
    omega
  · show signZ ((readsCell z).2 3) -
          signZ ((readsCell (knockIn cellIn (knockIn cellIn (knockIn cellIn z)))).2 7) ≠ 0 ∨
        signZ ((readsCell z).2 7) +
          signZ ((readsCell (knockIn cellIn (knockIn cellIn (knockIn cellIn z)))).2 3) ≠ 0
    rw [e5, e6]
    left
    omega
  · show ¬ (signZ ((readsCell z).2 3) +
          signZ ((readsCell (knockIn cellIn (knockIn cellIn (knockIn cellIn z)))).2 7) ≠ 0 ∨
        signZ ((readsCell z).2 7) -
          signZ ((readsCell (knockIn cellIn (knockIn cellIn (knockIn cellIn z)))).2 3) ≠ 0)
    rw [e5, e6]
    rintro (h | h) <;> omega
  · show signZ ((readsCell z).2 3) - signZ ((readsCell z).2 7) ≠ 0 ∨
        signZ ((readsCell z).2 7) + signZ ((readsCell z).2 3) ≠ 0
    by_cases h : signZ ((readsCell z).2 3) - signZ ((readsCell z).2 7) = 0
    · right
      omega
    · left
      exact h
  · show signZ ((readsCell z).2 3) + signZ ((readsCell z).2 7) ≠ 0 ∨
        signZ ((readsCell z).2 7) - signZ ((readsCell z).2 3) ≠ 0
    by_cases h : signZ ((readsCell z).2 3) + signZ ((readsCell z).2 7) = 0
    · right
      omega
    · left
      exact h
  · show signZ ((readsCell z).2 3) - signZ ((readsCell (knockIn cellIn (knockIn cellIn z))).2 7) ≠ 0 ∨
        signZ ((readsCell z).2 7) + signZ ((readsCell (knockIn cellIn (knockIn cellIn z))).2 3) ≠ 0
    rw [e3, e4]
    by_cases h : signZ ((readsCell z).2 3) - -signZ ((readsCell z).2 7) = 0
    · right
      omega
    · left
      exact h
  · show signZ ((readsCell z).2 3) + signZ ((readsCell (knockIn cellIn (knockIn cellIn z))).2 7) ≠ 0 ∨
        signZ ((readsCell z).2 7) - signZ ((readsCell (knockIn cellIn (knockIn cellIn z))).2 3) ≠ 0
    rw [e3, e4]
    by_cases h : signZ ((readsCell z).2 3) + -signZ ((readsCell z).2 7) = 0
    · right
      omega
    · left
      exact h

/-- A knock of both modulators changes neither: after the turn each side is open or shut as before. -/
theorem with_the_rings_settled_a_knock_of_both_changes_no_side_that_is_open_after_the_turn
    (z1 z2 : St modulator) (h1 : APFPaper5.K1.SideAndRing.held (readsCell z1))
    (h2 : APFPaper5.K1.SideAndRing.held (readsCell z2)) (s : Bool) :
    APFPaper6.MarkWorld.SideOpen s
        (APFPaper6.MarkWorld.relay (numOfTwo (knockIn cellIn z1) (knockIn cellIn z2))) ↔
      APFPaper6.MarkWorld.SideOpen s (APFPaper6.MarkWorld.relay (numOfTwo z1 z2)) := by
  obtain ⟨⟨a1, a2⟩, _, _⟩ :=
    with_the_ring_settled_the_whole_signs_of_the_two_outputs_after_one_two_and_three_knocks z1 h1
  obtain ⟨⟨b1, b2⟩, _, _⟩ :=
    with_the_ring_settled_the_whole_signs_of_the_two_outputs_after_one_two_and_three_knocks z2 h2
  cases s
  · show (signZ ((readsCell (knockIn cellIn z1)).2 3) + signZ ((readsCell (knockIn cellIn z2)).2 7) ≠ 0 ∨
        signZ ((readsCell (knockIn cellIn z1)).2 7) - signZ ((readsCell (knockIn cellIn z2)).2 3) ≠ 0) ↔
      (signZ ((readsCell z1).2 3) + signZ ((readsCell z2).2 7) ≠ 0 ∨
        signZ ((readsCell z1).2 7) - signZ ((readsCell z2).2 3) ≠ 0)
    rw [a1, a2, b1, b2]
    constructor <;> rintro (h | h) <;> first | (left; omega) | (right; omega)
  · show (signZ ((readsCell (knockIn cellIn z1)).2 3) - signZ ((readsCell (knockIn cellIn z2)).2 7) ≠ 0 ∨
        signZ ((readsCell (knockIn cellIn z1)).2 7) + signZ ((readsCell (knockIn cellIn z2)).2 3) ≠ 0) ↔
      (signZ ((readsCell z1).2 3) - signZ ((readsCell z2).2 7) ≠ 0 ∨
        signZ ((readsCell z1).2 7) + signZ ((readsCell z2).2 3) ≠ 0)
    rw [a1, a2, b1, b2]
    constructor <;> rintro (h | h) <;> first | (left; omega) | (right; omega)

/-- In the mark world of 2026-11-20: the word "turn to the next axis, then gain the first side" can
follow two modulators that read alike, and cannot follow once one of them alone is knocked once; and a
knock of both leaves what such a word can follow as it was. -/
theorem in_the_mark_world_one_knock_alone_is_seen_in_what_can_follow_and_a_knock_of_both_is_not
    (z : St modulator) (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) (g : Fin 3)
    (rec : APFPaper6.MarkWorld.Rc → Bool) :
    APFPaper6.MarkWorld.InClass g (rec, numOfTwo z z) (APFPaper6.MarkWorld.gainAfterOne g true) ∧
      ¬ APFPaper6.MarkWorld.InClass g (rec, numOfTwo z (knockIn cellIn z))
        (APFPaper6.MarkWorld.gainAfterOne g true) ∧
      ∀ s : Bool,
        (APFPaper6.MarkWorld.InClass g (rec, numOfTwo (knockIn cellIn z) (knockIn cellIn z))
            (APFPaper6.MarkWorld.gainAfterOne g s) ↔
          APFPaper6.MarkWorld.InClass g (rec, numOfTwo z z)
            (APFPaper6.MarkWorld.gainAfterOne g s)) := by
  have h :=
    with_the_ring_settled_after_the_turn_a_quarter_apart_shuts_one_side_three_quarters_the_other_and_nought_or_a_half_neither
      z hz
  refine ⟨?_, ?_, ?_⟩
  · exact (APFPaper6.MarkWorld.a_gain_after_one_turn_can_follow_iff g true (rec, numOfTwo z z)).2
      h.2.2.1.1
  · intro hc
    exact h.1.1
      ((APFPaper6.MarkWorld.a_gain_after_one_turn_can_follow_iff g true
        (rec, numOfTwo z (knockIn cellIn z))).1 hc)
  · intro s
    rw [APFPaper6.MarkWorld.a_gain_after_one_turn_can_follow_iff,
      APFPaper6.MarkWorld.a_gain_after_one_turn_can_follow_iff]
    exact with_the_rings_settled_a_knock_of_both_changes_no_side_that_is_open_after_the_turn z z hz
      hz s

end APFMark.Wired
