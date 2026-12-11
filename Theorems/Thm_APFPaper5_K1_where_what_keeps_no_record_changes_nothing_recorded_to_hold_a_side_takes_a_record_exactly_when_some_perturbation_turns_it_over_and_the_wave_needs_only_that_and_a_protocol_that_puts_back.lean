/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFPaper5_K1_where_what_keeps_no_record_changes_nothing_recorded_to_hold_a_side_takes_a_record_exactly_when_some_perturbation_turns_it_over_and_the_wave_needs_only_that_and_a_protocol_that_puts_back
title: Where a protocol that keeps no record leaves the side as the perturbation left it: to hold a side takes a record exactly when some perturbation turns it over at a held state, which is exactly when the protocol that keeps no record does not hold it; and the wave without end needs only such a perturbation and a protocol that puts a held state back
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:28 Pacific time ("Yes, let’s keep going and bring as much of
 our other work in here as we can - keep an eye on the inputs, I want to know if some branch of our tree
 is not well defined. Also look for opportunities to prove a definition from existing machinery."). A
 direction. No ruling.
 CONSULTED FIRST. FOUNDATION_INPUTS revision 2026-11-20.2, B06: "A process that keeps no record changes
 nothing that is recorded." and "In every context some protocol draws no distinction." Thm_APFPaper1_
 Enforce_a_distinction_that_no_free_protocol_maintains_is_turned_over_by_some_perturbation_... (pass
 184): from "to hold takes a record" and a protocol that keeps none, some perturbation turns the side
 over. Thm_APFPaper5_K1_the_wave_without_end_needs_only_... (pass 198), whose proof Part 2 follows and
 which used its first three hypotheses only to get such a perturbation.
status: PARTS 1 AND 2 ARE PROVED ON NAMED HYPOTHESES, with no world. The hypothesis hstill is B06's last
 sentence TYPED on these data: the answer of a protocol to a perturbation is that protocol run from the
 state the perturbation leaves, and a protocol that keeps no record leaves the side as it finds it.
 That typing is this seat's and is not ruled. The hypothesis hturn, that some perturbation turns the
 side over at a held state, is NOT from the inputs: no input and no declared form says what a
 perturbation is. The reading hR is the author's reading of 2026-11-25 in the weaker typing of pass
 198. PART 3 is said of SUPPLIED data: the world of pass 197 with the crossings supplied as the
 perturbations. Nothing here follows from the declared forms.
statement: PART 1. To hold a side that a perturbation can turn over takes a record; the protocol that
 keeps no record fails to hold a side exactly when some perturbation turns it over; so, given a
 protocol that keeps no record, to hold takes a record exactly when some perturbation turns the side
 over. PART 2. A side that a perturbation turns over and a protocol puts back goes to and fro without
 end; no hypothesis on records is used. PART 3. In the world of several places a protocol that keeps no
 record leaves every side as the perturbation left it; a crossing turns the side of a carried place
 over; so to hold the side of a carried place takes a record; a state is held exactly when it is the
 physical state of the row marked at the carried places.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Theorems.Thm_APFPaper5_K1_the_wave_without_end_needs_only_that_no_run_of_perturbations_tells_the_returned_state_from_the_held_one
import Theorems.Thm_APFMark_in_the_world_of_several_places_to_hold_a_side_against_the_crossing_is_to_keep_its_record_the_wave_runs_without_end_at_one_bill_and_a_hop_moves_a_mark_from_one_place_to_another

set_option autoImplicit false

namespace APFPaper5.K1
open LawsOfForm APFPaper1.Enforce

/-! ## Part 1. Holding takes a record exactly when a perturbation turns the side over -/

/-- To hold a side that a perturbation can turn over takes a record. -/
theorem to_hold_a_side_that_a_perturbation_can_turn_over_takes_a_record {X P : Type*}
    (pert : Set (X → X)) (held : X → Prop) (d : X → Bool) (after : P → (X → X) → X → X)
    (keeps : P → Prop)
    (hstill : ∀ p, ¬ keeps p → ∀ t x, d (after p t x) = d (t x))
    (hturn : ∃ t ∈ pert, ∃ x, held x ∧ d (t x) ≠ d x) :
    ∀ p, MaintainsAgainst pert held d (after p) → keeps p := by
  intro p hm
  by_contra hk
  obtain ⟨t, ht, x, hx, hne⟩ := hturn
  exact hne ((hstill p hk t x).symm.trans (hm t ht x hx))

/-- A protocol that leaves the side as the perturbation left it fails to hold the side exactly when
some perturbation turns it over at a held state. -/
theorem what_changes_no_side_fails_to_hold_it_exactly_when_some_perturbation_turns_it_over
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X) (n : P) (hfree : ∀ t x, d (after n t x) = d (t x)) :
    ¬ MaintainsAgainst pert held d (after n) ↔ ∃ t ∈ pert, ∃ x, held x ∧ d (t x) ≠ d x := by
  constructor
  · intro h
    by_contra hno
    apply h
    intro t ht x hx
    rw [hfree]
    by_contra hne
    exact hno ⟨t, ht, x, hx, hne⟩
  · rintro ⟨t, ht, x, hx, hne⟩ hm
    exact hne ((hfree t x).symm.trans (hm t ht x hx))

/-- Given that what keeps no record leaves the side as the perturbation left it, and a protocol that
keeps no record: to hold the side takes a record exactly when some perturbation turns it over at a
held state. The hypothesis of pass 184 and the conclusion of pass 184 are one statement. -/
theorem to_hold_takes_a_record_exactly_when_some_perturbation_turns_the_side_over {X P : Type*}
    (pert : Set (X → X)) (held : X → Prop) (d : X → Bool) (after : P → (X → X) → X → X)
    (keeps : P → Prop)
    (hstill : ∀ p, ¬ keeps p → ∀ t x, d (after p t x) = d (t x))
    (n : P) (hn : ¬ keeps n) :
    (∀ p, MaintainsAgainst pert held d (after p) → keeps p) ↔
      ∃ t ∈ pert, ∃ x, held x ∧ d (t x) ≠ d x :=
  ⟨fun hdraw =>
      some_perturbation_turns_the_side_over pert held d after keeps hdraw n hn (hstill n hn),
    fun hturn =>
      to_hold_a_side_that_a_perturbation_can_turn_over_takes_a_record pert held d after keeps
        hstill hturn⟩

/-! ## Part 2. The wave needs only the perturbation and the putting back -/

/-- A side that a perturbation turns over at a held state, and that a protocol puts back as far as
runs of perturbations can tell, goes to and fro without end. No hypothesis on records is used. -/
theorem a_side_that_a_perturbation_turns_over_and_a_protocol_puts_back_goes_to_and_fro_without_end
    {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X)
    (hturn : ∃ t ∈ pert, ∃ x, held x ∧ d (t x) ≠ d x)
    (p : P) (hR : PutsBackAsFarAsRunsCanTell pert held d after p) :
    ∃ t ∈ pert, ∃ x, held x ∧ ∃ e : Nat → X, e 0 = x ∧
      ∀ j, held (e j) ∧ e (j + 1) = after p t (e j) ∧ ToldApartByNoRun pert d (e j) x ∧
        d (e j) = oscillator (d x) (2 * j) ∧ d (t (e j)) = oscillator (d x) (2 * j + 1) := by
  obtain ⟨t, ht, x, hx, hne⟩ := hturn
  have e1 : d (t x) = !(d x) := by
    cases h1 : d (t x) <;> cases h2 : d x <;> simp_all
  have inv : ∀ j, held ((fun y => after p t y)^[j] x) ∧
      ToldApartByNoRun pert d ((fun y => after p t y)^[j] x) x := by
    intro j
    induction j with
    | zero => exact ⟨hx, no_run_tells_a_state_from_itself pert d x⟩
    | succ j ih =>
      obtain ⟨hj, hsame⟩ := ih
      obtain ⟨hheld, hback⟩ := hR t ht _ hj
      have es : (fun y => after p t y)^[j + 1] x = after p t ((fun y => after p t y)^[j] x) :=
        Function.iterate_succ_apply' _ _ _
      rw [es]
      exact ⟨hheld, told_apart_by_no_run_passes_along pert d _ _ x hback hsame⟩
  refine ⟨t, ht, x, hx, fun j => (fun y => after p t y)^[j] x, rfl, fun j => ?_⟩
  obtain ⟨hj, hsame⟩ := inv j
  refine ⟨hj, Function.iterate_succ_apply' _ _ _, hsame, ?_, ?_⟩
  · have h0 : d ((fun y => after p t y)^[j] x) = d x :=
      hsame [] (fun s hs => absurd hs (List.not_mem_nil))
    show d ((fun y => after p t y)^[j] x) = oscillator (d x) (2 * j)
    rw [h0]
    exact (the_wave_at_even_and_at_odd_steps (d x) j).1.symm
  · have h1 : d (t ((fun y => after p t y)^[j] x)) = d (t x) :=
      hsame [t] (fun s hs => by rw [List.mem_singleton.mp hs]; exact ht)
    show d (t ((fun y => after p t y)^[j] x)) = oscillator (d x) (2 * j + 1)
    rw [h1, e1]
    exact (the_wave_at_even_and_at_odd_steps (d x) j).2.symm

end APFPaper5.K1

namespace APFMark.Places
open LawsOfForm APFPaper1.Enforce

/-! ## Part 3. In the world of several places -/

/-- In the world of several places a protocol that keeps no record leaves every side as the
perturbation left it. B06's last sentence, typed on the world's data, is a theorem there. -/
theorem in_the_world_of_several_places_a_protocol_that_keeps_no_record_leaves_every_side_as_it_finds_it
    (g : Nat) (q : Pr g) (hq : ¬ (maint g q).Nonempty) (d : Dist g) (t : Row g → Row g)
    (x : Row g) : reads g d (answered g q t x) = reads g d (t x) := by
  have hk : kept g q = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    exact hq ⟨i, Finset.mem_coe.mpr hi⟩
  have e := a_distinction_reads_the_value_at_its_place g d
  have e1 : reads g d (answered g q t x) = value (answered g q t x (placeOf g d)) := congrFun e _
  have e2 : reads g d (t x) = value (t x (placeOf g d)) := congrFun e _
  rw [e1, e2]
  exact a_protocol_that_keeps_no_record_changes_no_value_at_any_place g q hk (t x) (placeOf g d)

/-- A crossing turns the side of a carried place over, at a held state. -/
theorem in_the_world_of_several_places_a_crossing_turns_the_side_of_a_carried_place_over
    (g : Nat) (H : Finset (Fin (g + 1))) (i : Fin (g + 1)) (hi : i ∈ H) :
    ∃ t ∈ crossingsAt g H, ∃ x, heldAt g H x ∧
      reads g (dd g i) (t x) ≠ reads g (dd g i) x := by
  refine ⟨crossAt g i, ⟨i, hi, rfl⟩, rowOf g H, the_row_marked_at_the_carried_places_is_held g H,
    ?_⟩
  show value (crossAt g i (rowOf g H) i) ≠ value (rowOf g H i)
  rw [the_crossing_at_a_place_turns_its_side_over]
  cases value (rowOf g H i) <;> decide

/-- So to hold the side of a carried place takes a record: the hypothesis of pass 184, proved in the
world from B06's last sentence typed there and the crossing. -/
theorem in_the_world_of_several_places_to_hold_the_side_of_a_carried_place_takes_a_record
    (g : Nat) (H : Finset (Fin (g + 1))) (i : Fin (g + 1)) (hi : i ∈ H) :
    ∀ q : Pr g, MaintainsAgainst (crossingsAt g H) (heldAt g H) (reads g (dd g i))
      (answered g q) → (maint g q).Nonempty :=
  APFPaper5.K1.to_hold_a_side_that_a_perturbation_can_turn_over_takes_a_record (crossingsAt g H)
    (heldAt g H) (reads g (dd g i)) (answered g) (fun q => (maint g q).Nonempty)
    (fun q hq t x =>
      in_the_world_of_several_places_a_protocol_that_keeps_no_record_leaves_every_side_as_it_finds_it
        g q hq (dd g i) t x)
    (in_the_world_of_several_places_a_crossing_turns_the_side_of_a_carried_place_over g H i hi)

/-- A state is held exactly when it is the physical state of the row marked at the carried places. That
row's class is the carrier of the occupant in the data of pass 197, so the held states supplied at
pass 198 are fixed by those data. -/
theorem a_state_is_held_exactly_when_it_is_the_physical_state_of_the_row_marked_at_the_carried_places
    (g : Nat) (H : Finset (Fin (g + 1))) (x : Row g) :
    heldAt g H x ↔ follows g x = follows g (rowOf g H) := by
  constructor
  · intro hx
    exact two_held_states_are_one_physical_state g H x (rowOf g H) hx
      (the_row_marked_at_the_carried_places_is_held g H)
  · intro h i
    have hv := (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_place g
      x (rowOf g H)).mp h i
    rw [hv]
    exact the_row_marked_at_the_carried_places_is_held g H i

end APFMark.Places
