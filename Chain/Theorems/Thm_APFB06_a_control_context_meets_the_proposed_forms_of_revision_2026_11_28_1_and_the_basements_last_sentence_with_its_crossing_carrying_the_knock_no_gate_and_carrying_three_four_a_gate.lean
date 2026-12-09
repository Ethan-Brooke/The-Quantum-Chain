/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-03; not gated, not reviewed)
name: APFB06_a_control_context_meets_the_proposed_forms_of_revision_2026_11_28_1_and_the_basements_last_sentence_with_its_crossing_carrying_the_knock_no_gate_and_carrying_three_four_a_gate
title: A control context meets the proposed forms of revision 2026-11-28.1 and the basement's last sentence; with its crossing carrying the knock no word that keeps no record carries a gate, and with it carrying three-four the crossing done twice is a gate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 3 December, 19:52 Pacific: "yes", to this seat's offer to build a
 control world at the revision of 28 November with the basement's last sentence. A direction; not a ruling. The
 forms and the control context are those of Def_APFB06_ProposedFormsOfB06sRecordSentencesAndTheBasements
 LastSentenceAtRevision20261128AndAControlContextWhoseStepsCarryANumber, which are PROPOSED and certify nothing.
 Pass 351 (Thm_APFB06_a_step_that_loses_nothing_…) for a step that keeps the tie and loses nothing. Sib's note of
 18:58 for what the gate is.
status: Theorems about one SUPPLIED context against PROPOSED forms. Nothing here is derived from the inputs. The
 number each step carries is supplied; the forms do not read it.
statement: in words.
 1. The control context meets each proposed form: every combination of sides held, one record each, every record
    of a family, epsilon positive, some step drawing nothing, a step that keeps no record changing nothing
    recorded, the occupant drawing exactly its family, each member drawn alone, the pair wholly joint by the
    tie, finitely many states, and the basement's last sentence.
 2. In it a step that keeps no record costs nothing.
 3. The steps that keep no record are doing nothing and the crossing. The crossing turns both members, crosses
    each member at every state, and keeps the tie.
 4. A word that keeps no record keeps the tie and loses nothing, so, by pass 351, done twice it does nothing.
 5. With the crossing carrying the knock, every word that keeps no record carries one of the four units, so no
    such word carries a gate.
 6. With the crossing carrying three-four, the crossing done twice keeps no record, comes back at every state,
    and carries (-7, 24), whose powers keep their parts at 3 and 4 off the fives, so it is a gate.
 7. The headline: one context meets every proposed form, and under the one number it has no gate while under
    the other it has one.
what this shows, and what it does not:
 - The forms typed here, of B06's record sentences and joint clause, B02, B04 and the basement's last sentence,
   do not read the number a step carries. So they neither force a gate nor forbid one: the same context meets
   them with and without.
 - The basement's crossing is here the turning of both members, which keeps the tie (pass 351); with the knock as
   its number it gives the quarter turn and nothing finer, as the basement's own words have it.
 - Not shown: that B01, B07a, B07b or the untyped clauses of B06 do not decide it (by hand, none of them speaks of
   a number); that these forms are faithful; that a world whose numbers are counted from its ways, such as the
   one world, can meet them without the gate (on file only at earlier revisions: the one world at links of count
   nought); that the gate is present anywhere.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged. A joint record is not claimed to be, or
 to give, entanglement (ruling record of 2026-11-17).
-/
import Definitions.Def_APFB06_ProposedFormsOfB06sRecordSentencesAndTheBasementsLastSentenceAtRevision20261128AndAControlContextWhoseStepsCarryANumber
import Theorems.Thm_APFB06_a_step_that_loses_nothing_on_finitely_many_states_comes_back_and_on_a_joint_pair_a_step_that_keeps_the_tie_is_one_of_four_its_own_reverse_and_never_the_quarter_turn
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFB06.FormsAtRevision1128.Control

open APFPaper1.RecordOccupant APFB06.ByTheTie APFPaper6.TurnRule APFB06.FormsAtRevision1128 Function

/-- A state is allowed by the occupant exactly when it holds the two members opposed. -/
theorem a_state_is_allowed_exactly_when_it_holds_the_members_opposed (x : Bool × Bool) :
    x ∈ allowed allows K ↔ Bool.xor x.1 x.2 = true := by
  show (∀ r ∈ K, allows r x) ↔ _
  constructor
  · intro h
    exact h 2 (Finset.mem_singleton_self 2)
  · intro h r hr
    rw [Finset.mem_singleton.mp hr]
    exact h

/-- 1a. Every combination of sides of every finite family is held by some potential state. -/
theorem every_combination_of_sides_is_held : EveryCombinationHeld reads := by
  intro F f
  refine ⟨(f 0, f 1), fun d _ => ?_⟩
  fin_cases d <;> rfl

/-- 1b. One record each, and every record of a family. -/
theorem one_record_each_and_every_record_of_a_family :
    OneRecordEach recOf ∧ EveryRecordIsOfAFamily recOf of := by
  refine ⟨?_, ?_⟩
  swap
  · show (∀ d, of (recOf d) = {d}) ∧ ∀ r, (of r).Nonempty
    decide
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- 1c. Some step draws nothing, and a step that keeps no record changes nothing recorded. -/
theorem some_step_draws_nothing_and_one_that_keeps_no_record_changes_nothing_recorded :
    SomeStepDrawsNothing keeps ∧ RecordFreeChangesNothingRecorded allows K run keeps := by
  have key : ∀ g : Fin 5, keeps g = ∅ → ∀ x : Bool × Bool, allowsB 2 (run g x) = allowsB 2 x := by
    decide
  refine ⟨⟨0, by decide⟩, ?_⟩
  intro g hg r hr x
  rw [Finset.mem_singleton.mp hr]
  simp only [allows]
  rw [key g hg x]

/-- 1d. The occupant draws exactly its family, and each member is drawn alone by some step. -/
theorem the_occupant_draws_exactly_its_family_and_each_member_is_drawn_alone :
    OccupantDrawsExactlyItsFamily of K S ∧ EveryPartDrawnAlone recOf keeps S := by
  refine ⟨show K.biUnion of = S by decide, ?_⟩
  intro d _
  fin_cases d
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩

/-- 1e. The pair is wholly joint by the tie. -/
theorem the_pair_is_wholly_joint_by_the_tie : InstantiatedIrreduciblyJoint reads allows K S := by
  have opp : ∀ x : Bool × Bool, Bool.xor x.1 x.2 = true → x ∈ allowed allows K :=
    fun x h => (a_state_is_allowed_exactly_when_it_holds_the_members_opposed x).2 h
  refine ⟨by decide, fun x => Bool.xor x.1 x.2, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y h
    have h0 : x.1 = y.1 := h 0 (by decide)
    have h1 : x.2 = y.2 := h 1 (by decide)
    show Bool.xor x.1 x.2 = Bool.xor y.1 y.2
    rw [h0, h1]
  · exact ⟨(true, false), (true, true), by decide⟩
  · refine ⟨true, ⟨(true, false), opp _ rfl⟩, fun x hx => ?_⟩
    exact (a_state_is_allowed_exactly_when_it_holds_the_members_opposed x).1 hx
  · intro d _
    fin_cases d
    · exact ⟨⟨(true, false), opp _ rfl, rfl⟩, ⟨(false, true), opp _ rfl, rfl⟩⟩
    · exact ⟨⟨(false, true), opp _ rfl, rfl⟩, ⟨(true, false), opp _ rfl, rfl⟩⟩
  · intro F hF f
    have hsub : F ⊆ S ∧ ¬ S ⊆ F := Finset.ssubset_def.mp hF
    rcases Classical.em ((1 : Fin 2) ∈ F) with h1 | h1
    · rcases Classical.em ((0 : Fin 2) ∈ F) with h0 | h0
      · exfalso
        apply hsub.2
        intro e _
        fin_cases e
        · exact h0
        · exact h1
      · refine ⟨(!(f 1), f 1), opp _ (by cases f 1 <;> rfl), fun e he => ?_⟩
        fin_cases e
        · exact absurd he h0
        · rfl
    · refine ⟨(f 0, !(f 0)), opp _ (by cases f 0 <;> rfl), fun e he => ?_⟩
      fin_cases e
      · rfl
      · exact absurd he h1

/-- 1f. The basement's last sentence: the crossing keeps no record and crosses member a at every state. -/
theorem the_basements_last_sentence_holds : BasementLastSentence reads recOf K run keeps := by
  intro _
  refine ⟨1, by decide, 0, by decide, ?_⟩
  rintro ⟨a, b⟩
  show (!a) ≠ a
  cases a <;> decide

/-- 1. The control context meets every proposed form. -/
theorem the_control_context_meets_every_proposed_form :
    MeetsTheProposedForms reads allows recOf of K S run keeps 1 :=
  ⟨inferInstance, one_record_each_and_every_record_of_a_family.1,
    one_record_each_and_every_record_of_a_family.2, zero_lt_one,
    some_step_draws_nothing_and_one_that_keeps_no_record_changes_nothing_recorded.1,
    some_step_draws_nothing_and_one_that_keeps_no_record_changes_nothing_recorded.2,
    the_occupant_draws_exactly_its_family_and_each_member_is_drawn_alone.1,
    the_occupant_draws_exactly_its_family_and_each_member_is_drawn_alone.2,
    the_pair_is_wholly_joint_by_the_tie, every_combination_of_sides_is_held,
    the_basements_last_sentence_holds⟩

/-- 2. A step that keeps no record costs nothing. -/
theorem a_step_that_keeps_no_record_costs_nothing (g : Fin 5) (h : keeps g = ∅) : cost 1 keeps g = 0 := by
  simp only [cost, h, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- 3. The steps that keep no record are doing nothing and the crossing; the crossing turns both members,
crosses each member at every state, and keeps the tie. -/
theorem the_steps_that_keep_no_record_are_doing_nothing_and_the_crossing :
    (∀ g : Fin 5, keeps g = ∅ ↔ (g = 0 ∨ g = 1)) ∧
    (∀ x : Bool × Bool, run 1 x = (!x.1, !x.2)) ∧
    (∀ (d : Fin 2) (x : Bool × Bool), reads d (run 1 x) ≠ reads d x) ∧
    (∀ x : Bool × Bool, Bool.xor (run 1 x).1 (run 1 x).2 = Bool.xor x.1 x.2) := by
  refine ⟨by decide, fun x => rfl, ?_, ?_⟩
  · intro d x
    obtain ⟨a, b⟩ := x
    fin_cases d
    · show (!a) ≠ a
      cases a <;> decide
    · show (!b) ≠ b
      cases b <;> decide
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl

theorem a_word_that_keeps_no_record_is_made_of_doing_nothing_and_the_crossing :
    ∀ w : List (Fin 5), keepsW keeps w = ∅ → ∀ g ∈ w, g = 0 ∨ g = 1 := by
  intro w
  induction w with
  | nil => intro _ g hg; exact absurd hg List.not_mem_nil
  | cons g w ih =>
    intro h e he
    have h' : keeps g ∪ keepsW keeps w = ∅ := h
    rw [Finset.union_eq_empty] at h'
    rcases List.mem_cons.mp he with rfl | he'
    · exact (the_steps_that_keep_no_record_are_doing_nothing_and_the_crossing.1 e).1 h'.1
    · exact ih h'.2 e he'

/-- 4. A word that keeps no record keeps the tie and loses nothing, so done twice it does nothing. -/
theorem a_word_that_keeps_no_record_keeps_the_tie_loses_nothing_and_done_twice_does_nothing
    (w : List (Fin 5)) (h : keepsW keeps w = ∅) :
    (∀ x : Bool × Bool, Bool.xor (runW run w x).1 (runW run w x).2 = Bool.xor x.1 x.2) ∧
    Injective (runW run w) ∧ ∀ x, runW run w (runW run w x) = x := by
  have hw := a_word_that_keeps_no_record_is_made_of_doing_nothing_and_the_crossing w h
  have base : (∀ x : Bool × Bool, Bool.xor (runW run w x).1 (runW run w x).2 = Bool.xor x.1 x.2) ∧
      Injective (runW run w) := by
    clear h
    induction w with
    | nil => exact ⟨fun x => rfl, injective_id⟩
    | cons g w ih =>
      have ih' := ih (fun e he => hw e (List.mem_cons_of_mem g he))
      have e : runW run (g :: w) = run g ∘ runW run w := rfl
      rw [e]
      have hrun : (∀ x : Bool × Bool, Bool.xor (run g x).1 (run g x).2 = Bool.xor x.1 x.2) ∧
          Injective (run g) := by
        rcases hw g List.mem_cons_self with rfl | rfl
        · exact ⟨fun x => rfl, fun x y hxy => hxy⟩
        · refine ⟨fun x => ?_, fun x y hxy => ?_⟩
          · obtain ⟨a, b⟩ := x
            cases a <;> cases b <;> rfl
          · obtain ⟨a, b⟩ := x
            obtain ⟨c, d⟩ := y
            have h1 : (!a, !b) = (!c, !d) := hxy
            simp only [Prod.mk.injEq, Bool.not_inj_iff] at h1
            rw [h1.1, h1.2]
      refine ⟨fun x => ?_, hrun.2.comp ih'.2⟩
      show Bool.xor (run g (runW run w x)).1 (run g (runW run w x)).2 = Bool.xor x.1 x.2
      rw [hrun.1, ih'.1]
  exact ⟨base.1, base.2,
    APFB06.AStepThatLosesNothing.and_if_it_loses_nothing_it_done_twice_is_doing_nothing
      (runW run w) base.1 base.2⟩

/-- 5a. With the crossing carrying the knock, a word that keeps no record carries one of the four units. -/
theorem with_the_knock_a_word_that_keeps_no_record_carries_one_of_the_four_units :
    ∀ w : List (Fin 5), keepsW keeps w = ∅ →
      numW numKnock w = (1, 0) ∨ numW numKnock w = (0, 1) ∨ numW numKnock w = (-1, 0) ∨
        numW numKnock w = (0, -1) := by
  intro w
  induction w with
  | nil => intro _; exact Or.inl rfl
  | cons g w ih =>
    intro h
    have h' : keeps g ∪ keepsW keeps w = ∅ := h
    rw [Finset.union_eq_empty] at h'
    have hg := (the_steps_that_keep_no_record_are_doing_nothing_and_the_crossing.1 g).1 h'.1
    have e : numW numKnock (g :: w) = gmul (numKnock g) (numW numKnock w) := rfl
    rw [e]
    rcases hg with rfl | rfl <;> rcases ih h'.2 with h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

/-- 5. So, with the crossing carrying the knock, no word that keeps no record carries a gate. -/
theorem with_the_knock_no_word_that_keeps_no_record_carries_a_gate : ¬ HasGate keeps run numKnock := by
  rintro ⟨w, hk, -, hg⟩
  rcases with_the_knock_a_word_that_keeps_no_record_carries_one_of_the_four_units w hk with
    h | h | h | h <;> rw [h] at hg <;> exact hg 1 (by decide)

theorem a_product_of_two_numbers_at_three_and_four_off_the_fives_is_at_three_and_four_off_the_fives
    (a b c d : ℤ) (ha : a % 5 = 3) (hb : b % 5 = 4) (hc : c % 5 = 3) (hd : d % 5 = 4) :
    (gmul (a, b) (c, d)).1 % 5 = 3 ∧ (gmul (a, b) (c, d)).2 % 5 = 4 := by
  simp only [gmul]
  constructor
  · rw [Int.sub_emod, Int.mul_emod a c, Int.mul_emod b d, ha, hb, hc, hd]
    decide
  · rw [Int.add_emod, Int.mul_emod a d, Int.mul_emod b c, ha, hb, hc, hd]
    decide

/-- 6a. The powers of (-7, 24) keep their parts at 3 and 4 off the fives, so it is a gate. -/
theorem minus_seven_twenty_four_is_a_gate : IsGate (-7, 24) := by
  have key : ∀ n : ℕ, (Nat.iterate (gmul (-7, 24)) n (-7, 24)).1 % 5 = 3 ∧
      (Nat.iterate (gmul (-7, 24)) n (-7, 24)).2 % 5 = 4 := by
    intro n
    induction n with
    | zero => exact ⟨by decide, by decide⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact a_product_of_two_numbers_at_three_and_four_off_the_fives_is_at_three_and_four_off_the_fives
        (-7) 24 _ _ (by decide) (by decide) ih.1 ih.2
  intro n h
  have h4 := (key n).2
  rw [h] at h4
  exact absurd h4 (by decide)

/-- 6. With the crossing carrying three-four, the crossing done twice keeps no record, comes back at every
state, and carries a gate. -/
theorem with_three_four_the_crossing_done_twice_carries_a_gate : HasGate keeps run numThreeFour := by
  refine ⟨[1, 1], by decide, ?_, ?_⟩
  · funext x
    obtain ⟨a, b⟩ := x
    cases a <;> cases b <;> rfl
  · have e : numW numThreeFour [1, 1] = (-7, 24) := by decide
    rw [e]
    exact minus_seven_twenty_four_is_a_gate

/-- 7. The headline: one context meets every proposed form; with the knock it has no gate, with three-four
it has one. -/
theorem the_proposed_forms_neither_force_nor_forbid_the_gate :
    MeetsTheProposedForms reads allows recOf of K S run keeps 1 ∧ ¬ HasGate keeps run numKnock ∧
      HasGate keeps run numThreeFour :=
  ⟨the_control_context_meets_every_proposed_form, with_the_knock_no_word_that_keeps_no_record_carries_a_gate,
    with_three_four_the_crossing_done_twice_carries_a_gate⟩

end APFB06.FormsAtRevision1128.Control
