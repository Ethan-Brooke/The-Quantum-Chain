/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper5_K1_a_two_sided_defender_turns_the_fact_over_and_on_four_states_one_that_loses_nothing_is_a_half_turn_or_a_quarter_turn
title: A response that keeps a two-sided fact through a threat that turns it over must turn the fact over at every state; on the four states of a fact and one other bit, such a response that loses nothing is a half turn or a quarter turn, and it is a quarter turn exactly when what it leaves in the other bit depends on the side of the fact it finds
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's directions of 2026-11-25, 13:39 HST ("Let’s get motion first") and 13:58 HST ("Sibs box is
 remote and down. Everything should be on drive - go find it."). The four-state model is the one that the
 reference note "Reference - PROGRAM - Paper 1 Foundations (2026-09-06).md" (Google Drive file
 1X1xBYrB_qs8WR8u9SDzO5cwplprlMC11, modified 2026-10-14; read through the Drive connector) gives for the
 codebank check check_L_defense_requires_evaluator: states (f,r) of two bits, the fact F(f,r)=f, the threat
 p(f,r)=(1-f,r), the two-sided defence F(D(p(x)))=F(x). THE CODEBANK FILE (apf/gauge_quotient_ledger.py) AND
 THE SEPTEMBER AUDIT OF IT WERE NOT FOUND ON GOOGLE DRIVE AND WERE NOT READ BY THIS SEAT; the model is taken
 from that note's words, and from the seeker seat's report_defense_motion_check.py (Drive file
 1o7BYA7yyTtxLfWRbo87kzlD41Id_gryw), which states the same four states and the threat from the side the
 one-sided task pins. The last theorem of this
 seat's file of pass 182 (turning_one_fact_over_moves_what_tells_its_sides_apart_and_is_back_in_two_steps).
 Thm_APFPaper5_K1_moves_iff_quarter_turn (quarterOn_apply). The pull-back seat's
 Thm_APFB06_circle_world.lean as in its bundle v58 (sha256 735d29a3bcda3e5ba94cc3ca082b341d0954ba070bb790d667f90f5742f7fa60), line 208,
 "def turnP : Pl → Pl := fun p => (p.2, !p.1)", the quarter turn of the held place of its supplied two-sided
 world; that file is NOT imported and not carried, and the map is written out again in the last two theorems.
 The files imported are headed at earlier revisions of the inputs and consume none.
consumes_inputs: none.
named_hypotheses: none. Sentence IV of NOTE_derivation_pass_35_2026-11-13 is not a hypothesis of any theorem
 here; the quarter turn of the last two theorems meets it by theorems already on file.
statement: (two_sided_defence_turns_the_fact_over) for any states, a fact with two sides, a threat that turns
 the fact over at every state and reaches every state, and a response after which the fact is as it was
 before the threat: the response turns the fact over at every state.
 (turning_the_fact_over_is_a_two_sided_defence) the converse, for any threat that turns the fact over.
 (four_states_two_sided_defender_form) on the four states of a fact and one other bit, a response that turns
 the fact over and sends no two states to one adds to the other bit a bit that depends on the fact alone.
 (four_states_two_sided_defender_twice) taken twice, it leaves the fact as it was and adds to the other bit
 the sum of those two bits. (four_states_two_sided_defender_is_a_half_turn_or_a_quarter_turn) so either it
 undoes itself, or taken twice it turns the other bit over, is never back in two steps and is back in four.
 (four_states_two_sided_defender_is_a_quarter_turn_iff_the_rest_is_left_differently_on_the_two_sides) it is
 never back in two steps exactly when, from the same other bit, the other bit it leaves differs on the two
 sides of the fact; it undoes itself exactly when the other bit it leaves is the same on the two sides.
 (the_plain_turn_over_is_a_two_sided_defender_that_undoes_itself,
 the_turn_over_that_writes_the_fact_into_the_rest_is_a_quarter_turn) one response of each kind, so neither
 case is empty. (quarterOn_turns_over_whether_the_two_differ_and_writes_it_into_the_second,
 quarterOn_goes_with_the_four_state_quarter_turn) in this seat's model of holds, the quarter turn of a pair
 turns over the fact "the two are read differently" and adds that fact to the second of the pair: read on
 that fact and the second of the pair, it is the four-state quarter turn of the theorem before.
 (the_quarter_turn_of_a_place_undoes_the_quarter_turn_of_a_pair,
 the_quarter_turn_of_a_place_turns_over_whether_its_two_bits_differ) the map (a,b) to (b, not a), which is
 how the pull-back seat's circle world turns its held place, undoes this seat's quarter turn of a pair read
 on the pair, and turns over whether the two bits of a place differ.
reading: the two-sided defence, as the reference note states it, is exactly the condition of the last theorem
 of pass 182, so that theorem applies to it: it moves, where the one-sided defender settles. It does not by
 itself give the second part of sentence IV. Of the responses that lose nothing, those that treat the other
 bit the same way on both sides of the fact undo themselves (the half turn); those that leave in the other
 bit which side they found are quarter turns. The quarter turn of this seat's model is of the second kind,
 for the fact "the two are read differently".
not_claimed: that the codebank's code is the model stated (the code was not read); that any process makes
 such a response; that a response must lose nothing; that sentence IV is derived, or that motion is derived
 from the inputs; anything about the original process, its task, J or its bill; anything about more than
 four states except the first two theorems and the two on this seat's quarter turn; that the pull-back
 seat's two-sided world is a world of the inputs (it is a supplied world); anything continuous.
-/
import Theorems.Thm_APFPaper5_K1_a_hold_that_settles_moves_nothing_one_that_undoes_itself_is_back_in_two_steps_and_the_quarter_turn_is_two_such_that_do_not_commute

set_option autoImplicit false
namespace APFPaper5.K1

theorem two_sided_defence_turns_the_fact_over {X : Type*} (fact : X → Bool) (threat resp : X → X)
    (hthreat : ∀ x, fact (threat x) = !(fact x)) (honto : Function.Surjective threat)
    (hkeep : ∀ x, fact (resp (threat x)) = fact x) : ∀ y, fact (resp y) = !(fact y) := by
  intro y
  obtain ⟨x, rfl⟩ := honto y
  rw [hkeep, hthreat, Bool.not_not]

theorem turning_the_fact_over_is_a_two_sided_defence {X : Type*} (fact : X → Bool)
    (threat resp : X → X) (hthreat : ∀ x, fact (threat x) = !(fact x))
    (hresp : ∀ y, fact (resp y) = !(fact y)) : ∀ x, fact (resp (threat x)) = fact x := by
  intro x
  rw [hresp, hthreat, Bool.not_not]

theorem four_states_two_sided_defender_form (D : Bool × Bool → Bool × Bool)
    (hD : ∀ y, (D y).1 = !y.1) (hinj : Function.Injective D) (f r : Bool) :
    D (f, r) = (!f, xor (D (f, false)).2 r) := by
  cases r with
  | false =>
    refine Prod.ext (hD (f, false)) ?_
    show (D (f, false)).2 = xor (D (f, false)).2 false
    rw [Bool.xor_false]
  | true =>
    refine Prod.ext (hD (f, true)) ?_
    show (D (f, true)).2 = xor (D (f, false)).2 true
    have hne : (D (f, true)).2 ≠ (D (f, false)).2 := by
      intro h
      have h2 : D (f, true) = D (f, false) :=
        Prod.ext ((hD (f, true)).trans (hD (f, false)).symm) h
      have h3 := congrArg Prod.snd (hinj h2)
      exact Bool.noConfusion h3
    revert hne
    cases (D (f, true)).2 <;> cases (D (f, false)).2 <;> decide

theorem four_states_two_sided_defender_twice (D : Bool × Bool → Bool × Bool)
    (hD : ∀ y, (D y).1 = !y.1) (hinj : Function.Injective D) (f r : Bool) :
    D (D (f, r)) = (f, xor (xor (D (false, false)).2 (D (true, false)).2) r) := by
  rw [four_states_two_sided_defender_form D hD hinj f r,
    four_states_two_sided_defender_form D hD hinj (!f) _]
  cases f with
  | false =>
    show ((!!false), xor (D (true, false)).2 (xor (D (false, false)).2 r)) =
      (false, xor (xor (D (false, false)).2 (D (true, false)).2) r)
    cases r <;> cases (D (false, false)).2 <;> cases (D (true, false)).2 <;> rfl
  | true =>
    show ((!!true), xor (D (false, false)).2 (xor (D (true, false)).2 r)) =
      (true, xor (xor (D (false, false)).2 (D (true, false)).2) r)
    cases r <;> cases (D (false, false)).2 <;> cases (D (true, false)).2 <;> rfl

theorem four_states_two_sided_defender_is_a_half_turn_or_a_quarter_turn
    (D : Bool × Bool → Bool × Bool) (hD : ∀ y, (D y).1 = !y.1) (hinj : Function.Injective D) :
    (∀ y, D (D y) = y) ∨
      ((∀ y, D (D y) = (y.1, !y.2)) ∧ (∀ y, D (D y) ≠ y) ∧ ∀ y, D (D (D (D y))) = y) := by
  have h2 := four_states_two_sided_defender_twice D hD hinj
  cases hs : xor (D (false, false)).2 (D (true, false)).2 with
  | false =>
    left
    rintro ⟨f, r⟩
    rw [h2, hs, Bool.false_xor]
  | true =>
    right
    have hq : ∀ y : Bool × Bool, D (D y) = (y.1, !y.2) := by
      rintro ⟨f, r⟩
      rw [h2, hs, Bool.true_xor]
    refine ⟨hq, ?_, ?_⟩
    · rintro ⟨f, r⟩ h
      rw [hq] at h
      have h3 := congrArg Prod.snd h
      revert h3
      cases f <;> cases r <;> decide
    · rintro ⟨f, r⟩
      rw [hq, hq]
      show (f, !!r) = (f, r)
      rw [Bool.not_not]

theorem four_states_two_sided_defender_is_a_quarter_turn_iff_the_rest_is_left_differently_on_the_two_sides
    (D : Bool × Bool → Bool × Bool) (hD : ∀ y, (D y).1 = !y.1) (hinj : Function.Injective D) :
    ((∀ y, D (D y) ≠ y) ↔ ∀ r, (D (false, r)).2 ≠ (D (true, r)).2) ∧
      ((∀ y, D (D y) = y) ↔ ∀ r, (D (false, r)).2 = (D (true, r)).2) := by
  have h2 := four_states_two_sided_defender_twice D hD hinj
  have hf := four_states_two_sided_defender_form D hD hinj
  have e0 : ∀ r, (D (false, r)).2 = xor (D (false, false)).2 r := fun r => by rw [hf false r]
  have e1 : ∀ r, (D (true, r)).2 = xor (D (true, false)).2 r := fun r => by rw [hf true r]
  constructor
  · constructor
    · intro h r hr
      apply h (false, r)
      rw [h2]
      rw [e0, e1] at hr
      revert hr
      cases r <;> cases (D (false, false)).2 <;> cases (D (true, false)).2 <;> decide
    · rintro h ⟨f, r⟩ hy
      rw [h2] at hy
      have h3 := congrArg Prod.snd hy
      apply h false
      rw [e0, e1]
      revert h3
      cases f <;> cases r <;> cases (D (false, false)).2 <;> cases (D (true, false)).2 <;> decide
  · constructor
    · intro h r
      have h3 := congrArg Prod.snd ((h2 false r).symm.trans (h (false, r)))
      rw [e0, e1]
      revert h3
      cases r <;> cases (D (false, false)).2 <;> cases (D (true, false)).2 <;> decide
    · rintro h ⟨f, r⟩
      rw [h2]
      have h3 := h false
      rw [e0, e1] at h3
      revert h3
      cases f <;> cases r <;> cases (D (false, false)).2 <;> cases (D (true, false)).2 <;> decide

theorem the_plain_turn_over_is_a_two_sided_defender_that_undoes_itself :
    (∀ y : Bool × Bool, ((fun z : Bool × Bool => (!z.1, z.2)) y).1 = !y.1) ∧
      Function.Injective (fun z : Bool × Bool => (!z.1, z.2)) ∧
      ∀ y : Bool × Bool, (fun z : Bool × Bool => (!z.1, z.2)) ((fun z : Bool × Bool => (!z.1, z.2)) y) = y := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    revert h1 h2
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl

theorem the_turn_over_that_writes_the_fact_into_the_rest_is_a_quarter_turn :
    (∀ y : Bool × Bool, ((fun z : Bool × Bool => (!z.1, xor z.1 z.2)) y).1 = !y.1) ∧
      Function.Injective (fun z : Bool × Bool => (!z.1, xor z.1 z.2)) ∧
      (∀ y : Bool × Bool, (fun z : Bool × Bool => (!z.1, xor z.1 z.2))
        ((fun z : Bool × Bool => (!z.1, xor z.1 z.2)) y) = (y.1, !y.2)) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    revert h1 h2
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl

theorem quarterOn_turns_over_whether_the_two_differ_and_writes_it_into_the_second {D : Type*}
    [DecidableEq D] (d1 d2 : D) (hne : d1 ≠ d2) (v : D → Bool) :
    xor (quarterOn d1 d2 v d1) (quarterOn d1 d2 v d2) = !(xor (v d1) (v d2)) ∧
      quarterOn d1 d2 v d2 = xor (xor (v d1) (v d2)) (v d2) := by
  obtain ⟨h1, h2, _⟩ := quarterOn_apply d1 d2 hne v
  rw [h1, h2]
  cases v d1 <;> cases v d2 <;> exact ⟨rfl, rfl⟩

theorem quarterOn_goes_with_the_four_state_quarter_turn {D : Type*} [DecidableEq D] (d1 d2 : D)
    (hne : d1 ≠ d2) (v : D → Bool) :
    (xor (quarterOn d1 d2 v d1) (quarterOn d1 d2 v d2), quarterOn d1 d2 v d2) =
      (fun z : Bool × Bool => (!z.1, xor z.1 z.2)) (xor (v d1) (v d2), v d2) := by
  obtain ⟨h1, h2⟩ := quarterOn_turns_over_whether_the_two_differ_and_writes_it_into_the_second d1 d2 hne v
  exact Prod.ext h1 h2

theorem the_quarter_turn_of_a_place_undoes_the_quarter_turn_of_a_pair {D : Type*} [DecidableEq D]
    (d1 d2 : D) (hne : d1 ≠ d2) (v : D → Bool) :
    (fun p : Bool × Bool => (p.2, !p.1)) (quarterOn d1 d2 v d1, quarterOn d1 d2 v d2) =
      (v d1, v d2) := by
  obtain ⟨h1, h2, _⟩ := quarterOn_apply d1 d2 hne v
  rw [h1, h2]
  show (v d1, !!(v d2)) = (v d1, v d2)
  rw [Bool.not_not]

theorem the_quarter_turn_of_a_place_turns_over_whether_its_two_bits_differ (p : Bool × Bool) :
    xor ((fun q : Bool × Bool => (q.2, !q.1)) p).1 ((fun q : Bool × Bool => (q.2, !q.1)) p).2 =
      !(xor p.1 p.2) := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> rfl

end APFPaper5.K1
