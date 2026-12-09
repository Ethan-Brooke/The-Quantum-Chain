/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_in_the_mark_world_four_rounds_of_the_three_axes_keep_no_record_and_reverse_what_is_held_so_the_sign_of_a_part_is_a_mark_that_re_enters_and_no_record_or_side_reads_it
title: In the mark world four rounds of the three axes keep no record and reverse what is held. So the sign of a
 part is a mark that re-enters, no record or side reads it, and twice round it is back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-02 11:29 Pacific: "yes, The occupant of record keeps a record of both its
 marks but the occupant in raw form is in superposition - a mobious strip. is this part of what we will try in
 lean next?" His words are NOT recorded here as a ruling. The builder's theorems of the mark world: four rounds of
 the three axes are the reverse, sixty-four times; the word of three turns runs from every state and keeps no
 record. The basement's typed terms of 2026-11-26 (APFSib.Basement: ReEnters, HeldOn, HeldOnD). This seat's
 rows 279 and 283.
status: PROVED, from the files named. The mark world is SUPPLIED. That its step of re-entry is four rounds of the
 three axes is a typing CHOICE of this seat and is not ruled. The sign of a part is a reading of the raw state and
 not one of the context's distinctions as the source data types them. No form of an input is typed or proposed.
 CORRECTS the note of row 283, which said that the small worlds hold nothing by their own steps: the mark world
 holds the sign. Row 283's Lean stands; its theorems 9 and 10 are of the records and of whether a side is open.
statement: in words.
 1. (any_number_of_turns_to_the_next_axis_is_a_word_that_keeps_no_record,
    in_the_mark_world_four_rounds_of_the_three_axes_are_a_word_that_keeps_no_record_and_takes_a_state_to_its_reverse)
    Any number of turns is a word that keeps no record. So from every state a word that keeps no record, the one
    of twelve turns, runs to the state once round. The arithmetic is the builder's.
 2. (once_round_every_record_reads_as_before_and_each_side_is_open_or_shut_as_before) Once round, every record
    reads as before and each side is open or shut as before.
 3. (once_round_each_part_is_its_own_reverse_sixty_four_times) Once round, each part is its own reverse,
    sixty-four times.
 4. (twice_round_each_part_is_as_it_was_four_thousand_and_ninety_six_times) Twice round, each part is as it was,
    4096 times.
 5. (once_round_the_sign_of_a_part_that_is_not_nought_reads_the_other_way,
    twice_round_the_sign_of_a_part_reads_as_before) Once round the sign of a part that is not nought reads the
    other way. Twice round the sign of every part reads as before.
 6. (after_any_number_of_rounds_the_records_are_as_they_were_and_a_part_is_a_power_of_its_reverse) After any
    number of rounds the records are as they were, and a part is the first part times that power of -64.
 7. (the_sign_of_a_part_that_is_not_nought_is_a_mark_that_re_enters_along_the_rounds) Along the rounds, the sign
    of a part that is not nought is a mark that re-enters.
 8. (a_state_the_records_allow_is_held_on_the_sign_of_each_part_that_is_not_nought) Where what the kept records
    allow turns only on the records, a state they allow is held, in the basement's typed terms, on the sign of
    each of its parts that is not nought.
 9. (a_state_that_holds_something_and_that_the_records_allow_is_held_on_the_sign_of_some_part) So every such
    state whose number is not nought is held on the sign of some part.
 10. (the_sign_of_a_part_that_is_nought_is_at_rest_and_is_not_a_mark_that_re_enters) The sign of a part that is
    nought is at rest: it is not a mark that re-enters.
 11. (a_reading_that_a_step_turns_over_is_not_one_that_the_step_leaves_as_it_was) A reading that a step turns
    over at some state is not among the readings the step leaves as they were. Said for B06's sentence that a
    process which keeps no record changes nothing that is recorded: what such a step turns over is not recorded.
 12. (going_once_round_again_keeps_the_sign_against_once_round) The limit for the hinge. Against the one
    perturbation of going once round, the answer of going once round again keeps the sign of every part, at
    every state. By theorem 1 that answer is what a word that keeps no record does. So the sign is maintained
    by what keeps no record, and "what maintains it draws it" is not so of the sign.
note: Nothing here says the author's Möbius strip is this and no other thing, or that the one world has it. The
 hinge does not follow for the sign, by 12. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OnceRoundInTheMarkWorldTheStateAfterFourRoundsOfTheThreeAxesAPartOfTheNumberAndTheSignOfAPart
import Definitions.Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords
import Theorems.Thm_APFPaper6_a_mark_and_a_making_at_a_place
import Theorems.Thm_APFSib_the_still_world_against_the_basements_last_sentence_as_installed_no_word_of_it_crosses_any_reading_and_on_the_records_the_mark_world_is_no_different
import Definitions.Def_APFPaper1_Enforce_MaintainsAgainst
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.OnceRoundThm

open APFPaper1.Continuation APFSib.Basement APFSib.StillBasementThm APFPaper6.TurnRule3 APFPaper6.MarkWorld
open APFSib.OnceRound

/-- Any number of turns to the next axis is a word that keeps no record: from every state it runs to the state
with the same records and the number relayed that many times. -/
theorem any_number_of_turns_to_the_next_axis_is_a_word_that_keeps_no_record (n : ℕ) :
    ∀ (g0 g : Fin 3) (x : St), ∃ (h : Fin 3) (W : Word Fr g h),
      Executes step W x (x.1, relay^[n] x.2) ∧
        keptByFragments (Rec := fun _ => Rc) keptFrag g0 W = ∅ := by
  induction n with
  | zero =>
      intro g0 g x
      exact ⟨g, Word.nil g, rfl, rfl⟩
  | succ n ih =>
      intro g0 g x
      obtain ⟨h, W, hex, hk⟩ := ih g0 (g + 1) (x.1, relay x.2)
      refine ⟨h, Word.cons (Fr.cross g) W, ⟨(x.1, relay x.2), ⟨trivial, rfl⟩, hex⟩, ?_⟩
      show keptFrag g0 g (g + 1) (Fr.cross g) ∪ keptByFragments (Rec := fun _ => Rc) keptFrag g0 W = ∅
      rw [hk, Finset.union_empty]
      rfl

/-- **Four rounds of the three axes are a word that keeps no record and takes a state to its reverse.** -/
theorem in_the_mark_world_four_rounds_of_the_three_axes_are_a_word_that_keeps_no_record_and_takes_a_state_to_its_reverse
    (g : Fin 3) (x : St) :
    ∃ (h : Fin 3) (W : Word Fr g h), Executes step W x (onceRound x) ∧
      keptByFragments (Rec := fun _ => Rc) keptFrag g W = ∅ := by
  obtain ⟨h, W, hex, hk⟩ := any_number_of_turns_to_the_next_axis_is_a_word_that_keeps_no_record 12 g g x
  have e : ((x.1, relay^[12] x.2) : St) = onceRound x :=
    Prod.ext rfl (four_rounds_of_the_three_axes_are_the_reverse x.2)
  rw [e] at hex
  exact ⟨h, W, hex, hk⟩

/-- **Once round, every record reads as before and each side is open or shut as before.** -/
theorem once_round_every_record_reads_as_before_and_each_side_is_open_or_shut_as_before (x : St) (s : Bool) :
    (onceRound x).1 = x.1 ∧ (SideOpen s (onceRound x).2 ↔ SideOpen s x.2) := by
  refine ⟨rfl, ?_⟩
  cases s
  · show (-64 * x.2.y ≠ 0 ∨ -64 * x.2.z ≠ 0) ↔ (x.2.y ≠ 0 ∨ x.2.z ≠ 0)
    constructor
    · rintro (h | h)
      · left
        omega
      · right
        omega
    · rintro (h | h)
      · left
        omega
      · right
        omega
  · show (-64 * x.2.r ≠ 0 ∨ -64 * x.2.x ≠ 0) ↔ (x.2.r ≠ 0 ∨ x.2.x ≠ 0)
    constructor
    · rintro (h | h)
      · left
        omega
      · right
        omega
    · rintro (h | h)
      · left
        omega
      · right
        omega

/-- **Once round, each part is its own reverse, sixty-four times.** -/
theorem once_round_each_part_is_its_own_reverse_sixty_four_times (j : Fin 4) (x : St) :
    partOf j (onceRound x).2 = -64 * partOf j x.2 := by
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl

/-- **Twice round, each part is as it was, 4096 times.** -/
theorem twice_round_each_part_is_as_it_was_four_thousand_and_ninety_six_times (j : Fin 4) (x : St) :
    partOf j (onceRound (onceRound x)).2 = 4096 * partOf j x.2 := by
  rw [once_round_each_part_is_its_own_reverse_sixty_four_times,
    once_round_each_part_is_its_own_reverse_sixty_four_times]
  ring

/-- A whole number that is not nought, and its reverse sixty-four times, are on opposite sides of nought. -/
theorem a_whole_number_not_nought_and_its_reverse_sixty_four_times_are_on_opposite_sides_of_nought (m : ℤ)
    (hm : m ≠ 0) : decide (0 < -64 * m) = !decide (0 < m) := by
  by_cases h : 0 < m
  · have h2 : ¬ (0 < -64 * m) := by omega
    rw [decide_eq_true h, decide_eq_false h2]
    rfl
  · have h2 : 0 < -64 * m := by omega
    rw [decide_eq_false h, decide_eq_true h2]
    rfl

/-- **Once round, the sign of a part that is not nought reads the other way.** -/
theorem once_round_the_sign_of_a_part_that_is_not_nought_reads_the_other_way (j : Fin 4) (x : St)
    (hne : partOf j x.2 ≠ 0) : signOf j (onceRound x) = !signOf j x := by
  show decide (0 < partOf j (onceRound x).2) = !decide (0 < partOf j x.2)
  rw [once_round_each_part_is_its_own_reverse_sixty_four_times]
  exact a_whole_number_not_nought_and_its_reverse_sixty_four_times_are_on_opposite_sides_of_nought _ hne

/-- **Twice round, the sign of every part reads as before.** -/
theorem twice_round_the_sign_of_a_part_reads_as_before (j : Fin 4) (x : St) :
    signOf j (onceRound (onceRound x)) = signOf j x := by
  show decide (0 < partOf j (onceRound (onceRound x)).2) = decide (0 < partOf j x.2)
  rw [twice_round_each_part_is_as_it_was_four_thousand_and_ninety_six_times]
  by_cases h : 0 < partOf j x.2
  · have h2 : 0 < 4096 * partOf j x.2 := by omega
    rw [decide_eq_true h, decide_eq_true h2]
  · have h2 : ¬ (0 < 4096 * partOf j x.2) := by omega
    rw [decide_eq_false h, decide_eq_false h2]

/-- **After any number of rounds the records are as they were, and a part is a power of its reverse.** -/
theorem after_any_number_of_rounds_the_records_are_as_they_were_and_a_part_is_a_power_of_its_reverse
    (j : Fin 4) (x : St) (t : ℕ) :
    (onceRound^[t] x).1 = x.1 ∧ partOf j (onceRound^[t] x).2 = (-64) ^ t * partOf j x.2 := by
  induction t with
  | zero =>
      refine ⟨rfl, ?_⟩
      show partOf j x.2 = (-64) ^ 0 * partOf j x.2
      ring
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1, ?_⟩
      rw [once_round_each_part_is_its_own_reverse_sixty_four_times, ih.2]
      ring

/-- **Along the rounds, the sign of a part that is not nought is a mark that re-enters.** -/
theorem the_sign_of_a_part_that_is_not_nought_is_a_mark_that_re_enters_along_the_rounds (j : Fin 4) (x : St)
    (hne : partOf j x.2 ≠ 0) : ReEnters (fun t => signOf j (onceRound^[t] x)) := by
  intro t
  show signOf j (onceRound^[t + 1] x) =
    LawsOfForm.value (LawsOfForm.Form.cross (LawsOfForm.normal (signOf j (onceRound^[t] x))))
  rw [the_crossing_read_by_the_basements_value_turns_a_value_over, Function.iterate_succ_apply']
  refine once_round_the_sign_of_a_part_that_is_not_nought_reads_the_other_way j _ ?_
  rw [(after_any_number_of_rounds_the_records_are_as_they_were_and_a_part_is_a_power_of_its_reverse j x t).2]
  exact mul_ne_zero (pow_ne_zero t (by norm_num)) hne

/-- **A state the records allow is held on the sign of each part that is not nought.** -/
theorem a_state_the_records_allow_is_held_on_the_sign_of_each_part_that_is_not_nought {Rec : Type*}
    (allows : Rec → St → Prop) (K : Finset Rec)
    (hrec : ∀ (r : Rec) (y z : St), y.1 = z.1 → allows r y → allows r z)
    (x : St) (hx : x ∈ APFPaper1.RecordOccupant.allowed allows K) (j : Fin 4) (hne : partOf j x.2 ≠ 0) :
    HeldOnD signOf allows K onceRound j x := by
  refine ⟨?_, the_sign_of_a_part_that_is_not_nought_is_a_mark_that_re_enters_along_the_rounds j x hne⟩
  intro t r hr
  exact hrec r x _
    (after_any_number_of_rounds_the_records_are_as_they_were_and_a_part_is_a_power_of_its_reverse j x t).1.symm
    (hx r hr)

/-- **Every state that holds something, and that the records allow, is held on the sign of some part.** -/
theorem a_state_that_holds_something_and_that_the_records_allow_is_held_on_the_sign_of_some_part {Rec : Type*}
    (allows : Rec → St → Prop) (K : Finset Rec)
    (hrec : ∀ (r : Rec) (y z : St), y.1 = z.1 → allows r y → allows r z)
    (x : St) (hx : x ∈ APFPaper1.RecordOccupant.allowed allows K) (hq : x.2 ≠ ⟨0, 0, 0, 0⟩) :
    ∃ j : Fin 4, HeldOnD signOf allows K onceRound j x := by
  have hsome : ∃ j : Fin 4, partOf j x.2 ≠ 0 := by
    by_contra hnone
    apply hq
    have h0 : partOf 0 x.2 = 0 := by
      by_contra h
      exact hnone ⟨0, h⟩
    have h1 : partOf 1 x.2 = 0 := by
      by_contra h
      exact hnone ⟨1, h⟩
    have h2 : partOf 2 x.2 = 0 := by
      by_contra h
      exact hnone ⟨2, h⟩
    have h3 : partOf 3 x.2 = 0 := by
      by_contra h
      exact hnone ⟨3, h⟩
    exact Num4.ext h0 h1 h2 h3
  obtain ⟨j, hj⟩ := hsome
  exact ⟨j, a_state_the_records_allow_is_held_on_the_sign_of_each_part_that_is_not_nought allows K hrec x hx j hj⟩

/-- **The sign of a part that is nought is at rest: it is not a mark that re-enters.** -/
theorem the_sign_of_a_part_that_is_nought_is_at_rest_and_is_not_a_mark_that_re_enters (j : Fin 4) (x : St)
    (h0 : partOf j x.2 = 0) : ¬ ReEnters (fun t => signOf j (onceRound^[t] x)) := by
  intro h
  have h1 : signOf j (onceRound x) =
      LawsOfForm.value (LawsOfForm.Form.cross (LawsOfForm.normal (signOf j x))) := h 0
  rw [the_crossing_read_by_the_basements_value_turns_a_value_over] at h1
  have e1 : signOf j x = false := by
    show decide (0 < partOf j x.2) = false
    rw [h0]
    rfl
  have e2 : signOf j (onceRound x) = false := by
    show decide (0 < partOf j (onceRound x).2) = false
    rw [once_round_each_part_is_its_own_reverse_sixty_four_times, h0]
    rfl
  rw [e1, e2] at h1
  exact Bool.noConfusion h1

/-- **Going once round again keeps the sign against once round.** The answer keeps no record, as this
file shows first. -/
theorem going_once_round_again_keeps_the_sign_against_once_round (j : Fin 4) :
    APFPaper1.Enforce.MaintainsAgainst ({onceRound} : Set (St → St)) (fun _ => True) (signOf j)
      (fun t x => onceRound (t x)) := by
  intro t ht x _
  have e : t = onceRound := ht
  rw [e]
  exact twice_round_the_sign_of_a_part_reads_as_before j x

/-- **A reading that a step turns over is not one that the step leaves as it was.** For B06's sentence that
a process which keeps no record changes nothing that is recorded: what such a step turns over is not
recorded. -/
theorem a_reading_that_a_step_turns_over_is_not_one_that_the_step_leaves_as_it_was {X D : Type*}
    (reads : D → X → Bool) (recorded : D → Prop) (re : X → X)
    (hkeep : ∀ d, recorded d → ∀ x, reads d (re x) = reads d x)
    (d : D) (x : X) (hturn : reads d (re x) ≠ reads d x) : ¬ recorded d :=
  fun h => hturn (hkeep d h x)

end APFSib.OnceRoundThm
