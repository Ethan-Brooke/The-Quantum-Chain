/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed,
 not released)
name: APFPaper6_in_the_world_with_the_tie_no_word_unmakes_a_record_one_ways_fragments_are_local_steps_and_no_run_of_local_steps_makes_or_undoes_a_tie
title: In the world with the tie no word unmakes a record; one way's fragments are steps local to that way; no run of local steps makes or undoes a tie; a making repeated keeps the same records; and the two sides of a mark have two records
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 15:43 Pacific time: "lets cnsult gauage and quantum form to fix what is
 broken before we move on". A direction. No ruling.
 What was consulted, in the codebank (this seat's local copies). apf/yang_mills_md_bridge.py,
 check_T_contextuality_implies_superadditive_cost: "(1) CLASSICAL CORRELATION", of which it says "it is
 SUBADDITIVE (a shared hidden bit lowers the joint distinction-count" and "Delta <= 0. NO gap."; and
 "(2) ENTANGLEMENT -- a non-factorizable quantum STATE (Schmidt rank > 1): the non-abelian colour singlet.
 Delta > 0". apf/class_transition.py: "a reverse is itself a resolution" and "(books its own floor -- no
 refund), so the ledger never returns."
 The author's rulings: 2026-11-20 09:53 HST, "Yes", to this seat's "is a record that a process keeps twice
 paid for once?"; 2026-11-14 02:51 HST, "There are no new distinctions - each one fired out of the big
 bang."; 2026-11-13 17:53 HST, "Yes, record is an alignment of distinctions."
 The world with the tie, its fragments and its theorems of 2026-11-20 are this seat's and are used as they
 stand: Thm_APFPaper6_the_tie_as_a_word_its_record_its_bill_and_the_story_of_a_tied_pair,
 Thm_APFPaper6_the_world_with_the_tie_meets_the_eight_declared_forms,
 Thm_APFPaper6_the_world_with_the_tie_meets_the_reduced_B06_with_the_bill_said_of_processes.
consumes_inputs: none. Every statement is about SUPPLIED data: the world with the tie. That world meets the
 eight declared forms and the proposed form of the reduced B06 with the bill said of processes, by the files
 just named. Nothing here is derived from the inputs. The clause on use is met by fiat there. A2's formal
 fidelity is NOT CERTIFIED and A2 is not used here.
statement: in words.
 1. No fragment of the world unmakes a record, and no word does. In pass 213 this was a named hypothesis;
    here it is a theorem of a world that meets the forms.
 2. In the book of the world, every record of the mark of the pair is joint and each way's record is its
    own.
 3. Every fragment that is one way's own is a step local to that way, in pass 213's typing. So that typing
    is met by a world on file and is not only this seat's choice.
 4. A making of the mark of the pair that changes what is recorded is reached by no run of local steps, and
    no run of local steps undoes it.
 5. A making repeated keeps the same records, for a way and for the mark of the pair.
 6. The two sides of a way's mark at a place have two records, and what keeps both bills two units. So
    gaining the other side later keeps a record of its own.
already on file and not proved again: a word that keeps no record is one to one
 (a_word_that_keeps_no_record_is_one_to_one); after a gain that side can be gained again and the other
 cannot (after_a_gain_that_side_can_be_gained_again_and_the_other_cannot, in the world of one mark); a
 making by one way anywhere changes nothing, over its branches, in what the other can gain next; a gain
 bills one record, a tie bills one and the story of a pair bills three; tying changes what can follow.
what this does NOT say: that the two sides can be gained one straight after the other (at one mark they
 cannot, by the theorem just named); that a record of the mark of the pair is the record of two
 distinctions (in the world's own data it is the record of one); that the modulator of the worlds of
 arrangements is in this world (it is not: the two are different supplied worlds); anything about how
 many records a long run keeps.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
axioms: see axiom_audit_pass214_the_world_with_the_tie_output.txt.
-/
import Definitions.Def_APFPaper6_TheBookOfTheWorldWithTheTieAndTheFragmentsOfOneWay
import Theorems.Thm_APFPaper6_the_tie_as_a_word_its_record_its_bill_and_the_story_of_a_tied_pair
import Theorems.Thm_APFMark_in_a_book_of_records_a_state_is_reached_by_local_steps_exactly_when_the_joint_records_agree_and_two_interfaces_cost_more_together_exactly_when_some_state_is_beyond_local_recovery

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TiedGrid

open APFMark.Joint (jointRec ownTo localStep locallyReached)

/-! ## No record is unmade -/

/-- No fragment of the world unmakes a record. -/
theorem no_fragment_unmakes_a_record {h k : Ctx} (f : Fr h k) (x : St) (r : Rc)
    (hr : x.1 r = true) : (act f x).1 r = true := by
  cases f with
  | rd w p s => exact hr
  | rdPair p u => exact hr
  | mk w p s =>
    simp only [act, made]
    rw [Function.update_apply]
    split
    · rfl
    · exact hr
  | mkPair p u =>
    simp only [act, madePair]
    rw [Function.update_apply]
    split
    · rfl
    · exact hr
  | tick1 => exact hr
  | tick2 => exact hr

/-- No word of the world unmakes a record. -/
theorem no_word_unmakes_a_record : {g h : Ctx} → (W : Word Fr g h) → ∀ (x y : St) (r : Rc),
    Executes step W x y → x.1 r = true → y.1 r = true
  | _, _, Word.nil _, x, y, r, h, hr => by
      have e : x = y := h
      rw [← e]
      exact hr
  | _, _, @Word.cons _ _ _ _ _ f w, x, y, r, h, hr => by
      obtain ⟨y1, hy1, hrest⟩ := h
      have e1 : y1 = act f x := hy1.2
      have h1 : y1.1 r = true := by
        rw [e1]
        exact no_fragment_unmakes_a_record f x r hr
      exact no_word_unmakes_a_record w y1 y r hrest h1

/-! ## The book of the world -/

/-- Every record of the mark of the pair is joint, and each way's record is its own. -/
theorem in_the_book_of_the_world_with_the_tie_every_record_of_the_mark_of_the_pair_is_joint_and_a_ways_record_is_its_own :
    (∀ r : V3 × Fin 3 × Fin 3 × Bool, jointRec tiedParty (Sum.inr r)) ∧
      ∀ (w : Bool) (r : TwoWaysGrid.Rc), r.1 = w → ownTo tiedParty w (Sum.inl r) := by
  refine ⟨?_, ?_⟩
  · intro r i h
    cases i
    · exact Bool.noConfusion (h true trivial)
    · exact Bool.noConfusion (h false trivial)
  · intro w r hw j hj
    have hj' : r.1 = j := hj
    exact hj'.symm.trans hw

/-- Every fragment that is one way's own is a step local to that way. -/
theorem a_fragment_that_is_one_ways_own_is_a_step_local_to_that_way (w : Bool) {g h : Ctx}
    (f : Fr g h) (hf : ofWay w f) (x : St) : localStep tiedParty w x.1 (act f x).1 := by
  intro a ha
  cases f with
  | rd w' p s => rfl
  | rdPair p u => rfl
  | mk w' p s =>
    have hw : w' = w := hf
    simp only [act, made]
    rw [Function.update_apply]
    split
    · rename_i e
      exfalso
      apply ha
      rw [e]
      intro j hj
      have hj' : w' = j := hj
      exact hj'.symm.trans hw
    · rfl
  | mkPair p u => exact absurd hf id
  | tick1 => rfl
  | tick2 => rfl

/-- A making of the mark of the pair that changes what is recorded is reached by no run of local
steps, and no run of local steps undoes it. -/
theorem a_making_of_the_mark_of_the_pair_is_reached_by_no_run_of_local_steps_and_none_undoes_it
    (c : Ctx) (p : V3) (u : Bool) (x : St) (hx : x.1 (pairRec c p u) = false) :
    ¬ locallyReached tiedParty x.1 (madePair c p u x).1 ∧
      ¬ locallyReached tiedParty (madePair c p u x).1 x.1 :=
  APFMark.Joint.a_state_that_keeps_a_joint_record_and_one_that_does_not_are_not_reached_from_one_another
    tiedParty (pairRec c p u)
    (in_the_book_of_the_world_with_the_tie_every_record_of_the_mark_of_the_pair_is_joint_and_a_ways_record_is_its_own.1
      _)
    x.1 (madePair c p u x).1 hx
    (a_making_of_the_mark_of_the_pair_keeps_its_own_record_and_no_record_of_either_way c p u x).1

/-! ## Repeating a making, and the other side -/

/-- A making by a way, repeated, keeps the same records. -/
theorem a_making_by_a_way_repeated_keeps_the_same_records (c : Ctx) (w : Bool) (p : V3) (s : Bool)
    (x : St) : (made c w p s (made c w p s x)).1 = (made c w p s x).1 := by
  simp [made]

/-- A making of the mark of the pair, repeated, keeps the same records. -/
theorem a_making_of_the_mark_of_the_pair_repeated_keeps_the_same_records (c : Ctx) (p : V3)
    (u : Bool) (x : St) : (madePair c p u (madePair c p u x)).1 = (madePair c p u x).1 := by
  simp [madePair]

/-- The two sides of a way's mark at a place have two records, and what keeps both bills two units. -/
theorem the_two_sides_of_a_ways_mark_have_two_records_and_what_keeps_both_bills_two_units (c : Ctx)
    (w : Bool) (p : V3) (s : Bool) :
    wayRec w c p s ≠ wayRec w c p (!s) ∧
      calibration c ({wayRec w c p s, wayRec w c p (!s)} : Finset Rc) = 2 := by
  have hne : wayRec w c p s ≠ wayRec w c p (!s) := by
    intro e
    simp [wayRec, TwoWaysGrid.recAt] at e
  refine ⟨hne, ?_⟩
  show (((({wayRec w c p s, wayRec w c p (!s)} : Finset Rc).card : ℕ) : NNReal)) = 2
  rw [Finset.card_pair hne]
  norm_num

end APFPaper6.TiedGrid
