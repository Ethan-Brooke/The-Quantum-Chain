/-
name: APFSib_the_ring_of_eight_marks_goes_one_way_round_when_what_it_is_given_is_crossed_so_given_a_form_of_how_two_stand_it_is_such_a_ring_and_three_crossings_are_one_step_back
title: The ring of eight marks goes one way round when what it is given is crossed, so given a form of how two stand it is such a ring, and three crossings are one step back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 put together (Closet sib/Research/P10_put_together_2026-12-23), 23 December 2026, 12:38, on the author's words to him of 12:26, "Ok, can we put this all together and then derive the missing pieces?"; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. one_way_round, read_off, its_outputs_tell_its_rest: from every rest, one crossing brings the ring to its next rest, one quarter on, and never back; and its two outputs tell its rest.
 2. it_is_between: so a ring of the calculus that is given any form of how two stand is a ring between them.
 3. there_is_one: and there is one that goes with both. It is given the one's drive crossed by the other's.
 4. three_crossings_are_one_back: a ring that is crossed three times for one step goes the other way round. one_output_at_a_time: a step of an occupant changes one of its two outputs.
note: So the calculus gives the direction to a ring that is given the two themselves, and not to one that is given other rings on the way. That one step of either is one crossing is a premise. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheRingOfEightMarksGivenAFormOfHowTwoStand
import Theorems.Thm_APFSib_if_a_ring_between_two_goes_one_quarter_on_or_stays_at_a_step_of_either_and_what_is_read_adds_in_each_then_it_is_read_off_the_pairs_of_their_two_numbers_and_turns_alike
import Definitions.Def_APFSib_ARingBetweenTwoWhatItIsGivenAndWhatIsReadOfTheFamilyOfEach

set_option autoImplicit false

namespace APFSib.TheCalculussRing

open APFSib.Proposition APFSib.PutTogether APFCalculus LawsOfForm

/-- **1. One way round.** Settled, and what it is given crossed: it settles again, and its outputs have gone one quarter on. From no rest do
they go back. -/
theorem one_way_round : ∀ (a : Bool) (s : Marks), eightStep a s = s →
    eightStep (!a) (turn (a, s)).2 = (turn (a, s)).2 ∧ outs (turn (a, s)).2 = knock (outs s) := by
  intro a s
  rw [every_state_is_a_ring_of_eight_sides s]
  generalize s 0 = b₀; generalize s 1 = b₁; generalize s 2 = b₂; generalize s 3 = b₃
  generalize s 4 = b₄; generalize s 5 = b₅; generalize s 6 = b₆; generalize s 7 = b₇
  revert a b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇
  decide

theorem read_off : ∀ (a : Bool) (s : Marks), eightStep a s = s →
    a = !(s 2 ^^ s 6) ∧ s = ring (!s 2 && s 6) (!s 2 && !s 6) (s 2) (!s 2) (s 2 && !s 6) (s 2 && s 6) (s 6) (!s 6) := by
  intro a s
  rw [every_state_is_a_ring_of_eight_sides s]
  generalize s 0 = b₀; generalize s 1 = b₁; generalize s 2 = b₂; generalize s 3 = b₃
  generalize s 4 = b₄; generalize s 5 = b₅; generalize s 6 = b₆; generalize s 7 = b₇
  revert a b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇
  decide

/-- its outputs tell its rest, and what it is given with it -/
theorem its_outputs_tell_its_rest : ∀ (a b : Bool) (s t : Marks), eightStep a s = s → eightStep b t = t → outs s = outs t → a = b ∧ s = t := by
  intro a b s t hs ht e
  have h2 : s 2 = t 2 := congrArg Prod.fst e
  have h6 : s 6 = t 6 := congrArg Prod.snd e
  obtain ⟨p, q⟩ := read_off a s hs; obtain ⟨p', q'⟩ := read_off b t ht
  exact ⟨by rw [p, p', h2, h6], by rw [q, q', h2, h6]⟩

/-- **2. So a ring of the calculus between two is a ring between two,** whatever form it is given. -/
theorem it_is_between {f : Stand → Stand → Bool} {r : Stand → Stand → Marks} (h : AtThePlace f r) : Between fun x y => outs (r x y) :=
  given_any_form (f := f) ⟨fun x y => by
      rw [h.one]; by_cases e : f (knock x) y = f x y
      · simp only [if_pos e]
      · simp only [if_neg e]; exact (one_way_round _ _ (h.settled x y)).2,
    fun x y => by
      rw [h.other]; by_cases e : f x (knock y) = f x y
      · simp only [if_pos e]
      · simp only [if_neg e]; exact (one_way_round _ _ (h.settled x y)).2⟩

/-- **3. And there is one that goes with both.** It is given the one's drive crossed by the other's. -/
theorem there_is_one : AtThePlace (fun x y => !((x.1 ^^ x.2) ^^ (y.1 ^^ y.2))) (fun x y => restAt (on x y)) ∧
    ∀ x y, outs (restAt (on x y)) = on x y ∧ num (on x y) = num x * num y := by
  refine ⟨⟨by decide, by decide, by decide⟩, by decide⟩

/-- **4. Three crossings are one step back.** So a ring crossed three times for one step of the other goes the other way round. -/
theorem three_crossings_are_one_back : ∀ (a : Bool) (s : Marks), eightStep a s = s → knock (outs (turn (turn (turn (a, s)))).2) = outs s := by
  intro a s
  rw [every_state_is_a_ring_of_eight_sides s]
  generalize s 0 = b₀; generalize s 1 = b₁; generalize s 2 = b₂; generalize s 3 = b₃
  generalize s 4 = b₄; generalize s 5 = b₅; generalize s 6 = b₆; generalize s 7 = b₇
  revert a b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇
  decide

/-- One step of an occupant changes one of its two outputs, not both. -/
theorem one_output_at_a_time : ∀ x : Stand, ((knock x).1 = x.1 ∧ (knock x).2 ≠ x.2) ∨ ((knock x).1 ≠ x.1 ∧ (knock x).2 = x.2) := by decide

end APFSib.TheCalculussRing
