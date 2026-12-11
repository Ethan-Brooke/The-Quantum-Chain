/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_the_world_of_one_place_meets_the_declared_forms_with_the_one_minimum_said_of_what_is_kept_and_where_a_form_fails_in_it
title: A world made of Spencer-Brown's arrangements at one place meets the declared forms on its supplied data, with the one minimum said of what is kept; the one minimum fails among protocols as drawn; with the crossing listed beside the distinction B02's second sentence fails; and the count of marks drawn is not fixed by what can follow
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-26, 05:41 Pacific time ("Yes, make the world"). The page that
 session EthanBrooke-01WrrBvt filed for this seat on 2026-11-25
 (TEE_UP_for_the_builder_seat_a_mark_world_that_meets_the_declared_forms_what_exists_what_is_asked_and_what_may_not_be_said).
 CONSULTED FIRST. Thm_APFPaper6_the_mark_world_meets_the_eight_declared_forms (this seat's, 2026-11-20),
 whose lemmas on the bill, on what a family needs and on the floor are followed here step for step.
 Thm_APFPaper1_familyCost_count (this seat's) for the family cost as a count of records.
 Thm_APFMark_a_step_with_no_mark_changes_no_value_... (this seat's, pass 191) for: what a place left open
 makes of an arrangement goes by its value; the least marks for each value. Def_APFPaper1_OneRecordEach
 and Def_APFPaper1_DrawingIsKeeping (this seat's drafts of sentences of B06 as they stand at revision
 2026-11-20.2). Def_APFB07a_ProtocolBinding (this seat's). Def_APFMark_TheWorldOfOnePlace for the data.
status: every theorem is said of SUPPLIED data (Def_APFMark_TheWorldOfOnePlace, where each item is named
 as a typing choice). Nothing here follows from the declared forms and nothing here is a statement about
 every world of them. B03 and B05 are recorded in the inputs file as retired as inputs and kept as derived
 statements; their forms are among those checked.
statement: PART 1. Two states have the same profile exactly when they have the same value; the distinction
 is fixed by what can follow; whether one mark is drawn is not fixed by what can follow; a reading fixed
 by what can follow is one of four. PART 2. With the crossing listed beside the distinction, not every
 combination of sides is held. PART 3. What a protocol keeps; its bill is the marks left when its
 arrangement is simplified, never more than the marks drawn and sometimes fewer; one that keeps no
 record changes no value; one that keeps the record leaves marked whatever it is given, and whatever a
 run of steps makes of what it is given; no protocol takes a mark away; the crossing and the eraser
 are not protocols and each changes a value. PART 4. The family cost is the number of records needed;
 the one distinction costs one record; the empty family costs nothing; every family costs no more
 than the capacity; at a capacity below one the one distinction is not admissible; the floor. PART 5. B06's declared form. PART 6. A2 said of
 protocols selects the protocol of the mark; among protocols as drawn the least bill is not at one
 protocol, nor at one up to rearranging; said of what is kept there is one minimum. PART 7. Counted by the marks drawn, the simple
 expression is selected; the least arrangement is not one as drawn and is one up to rearranging.
 PART 8. The world meets this seat's typed forms of two sentences of B06. PART 9. The declared forms.
note: A2 (B07a) is among the forms. Its formal fidelity is NOT CERTIFIED. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFMark_TheWorldOfOnePlace
import Definitions.Def_APFMark_TheWaveInMarksAndRunsOfSteps
import Definitions.Def_APFPaper1_OneRecordEach
import Theorems.Thm_APFMark_a_step_with_no_mark_changes_no_value_the_least_marks_for_a_value_are_at_the_simple_expression_and_erasing_takes_two_marks
import Theorems.Thm_APFPaper1_familyCost_count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFMark.OnePlace

open LawsOfForm

/-! ## Part 1. What can follow -/

theorem two_states_have_the_same_profile_exactly_when_they_have_the_same_value (g : Unit)
    (x y : Form) : follows g x = follows g y ↔ value x = value y := by
  constructor
  · intro h
    have h1 : (value x = true) = (value y = true) := congrFun h Hole.here
    by_cases hx : value x = true
    · rw [hx, Eq.mp h1 hx]
    · have hy : ¬ value y = true := fun hy => hx (Eq.mpr h1 hy)
      rw [Bool.not_eq_true] at hx hy
      rw [hx, hy]
  · intro h
    funext c
    show (value (fill c x) = true) = (value (fill c y) = true)
    rw [what_a_hole_makes_of_an_arrangement_goes_by_its_value c x y h]

theorem the_distinction_is_fixed_by_what_can_follow : Respects := by
  intro g d x y h
  have e : d.val = value := d.property
  rw [e]
  exact (two_states_have_the_same_profile_exactly_when_they_have_the_same_value g x y).mp h

/-- B01's descent fails for how an arrangement is drawn: the mark, and two marks side by side, have the
same profile, and one mark is drawn in the first only. -/
theorem whether_one_mark_is_drawn_is_not_fixed_by_what_can_follow (g : Unit) :
    ¬ APFB01.Descends (follows g) (fun x : Form => marksDrawn x = 1) := by
  rintro ⟨f, hf⟩
  have e : APFB01.physicalClass (follows g) marked =
      APFB01.physicalClass (follows g) (Form.beside marked marked) :=
    Quot.sound ((two_states_have_the_same_profile_exactly_when_they_have_the_same_value g marked
      (Form.beside marked marked)).mpr rfl)
  have h1 : f (APFB01.physicalClass (follows g) marked) := (hf marked).mp rfl
  rw [e] at h1
  have h2 : marksDrawn (Form.beside marked marked) = 1 := (hf (Form.beside marked marked)).mpr h1
  exact absurd h2 (by decide)

/-- A reading of arrangements that is fixed by what can follow is one of four: always unmarked, always
marked, the value, or the crossing of the value. So a place has one distinction and its crossing. -/
theorem a_reading_fixed_by_what_can_follow_is_one_of_four (g : Unit) (d : Form → Bool)
    (h : ∀ x y, follows g x = follows g y → d x = d y) :
    d = (fun _ => false) ∨ d = (fun _ => true) ∨ d = value ∨ d = fun x => !(value x) := by
  have key : ∀ x, d x = if value x = true then d marked else d Form.blank := by
    intro x
    by_cases hx : value x = true
    · rw [if_pos hx]
      exact h x marked ((two_states_have_the_same_profile_exactly_when_they_have_the_same_value
        g x marked).mpr hx)
    · rw [if_neg hx]
      rw [Bool.not_eq_true] at hx
      exact h x Form.blank ((two_states_have_the_same_profile_exactly_when_they_have_the_same_value
        g x Form.blank).mpr hx)
  cases hm : d marked <;> cases hb : d Form.blank
  · left
    funext x
    rw [key x, hm, hb]
    cases value x <;> rfl
  · right; right; right
    funext x
    rw [key x, hm, hb]
    cases value x <;> rfl
  · right; right; left
    funext x
    rw [key x, hm, hb]
    cases value x <;> rfl
  · right; left
    funext x
    rw [key x, hm, hb]
    cases value x <;> rfl

/-! ## Part 2. The crossing listed beside the distinction -/

/-- If the domain lists the crossing of the distinction beside the distinction, B02's second sentence
fails: no arrangement is on the marked side of both. -/
theorem with_the_crossing_listed_beside_the_distinction_not_every_combination_of_sides_is_held :
    ¬ APFB02.EveryCombinationHeld
      (fun (d : {f : Form → Bool // DeltaWithCrossing f}) (x : Form) => d.val x) := by
  intro h
  classical
  obtain ⟨x, hx⟩ := h {⟨value, Or.inl rfl⟩, ⟨fun x => !(value x), Or.inr rfl⟩} (fun _ => true)
  have h1 : value x = true := hx ⟨value, Or.inl rfl⟩ (by simp)
  have h2 : (!(value x)) = true := hx ⟨fun x => !(value x), Or.inr rfl⟩ (by simp)
  rw [h1] at h2
  exact absurd h2 (by decide)

/-! ## Part 3. The protocols -/

theorem every_protocol_is_the_protocol_of_an_arrangement (g : Unit) (p : Pr g) :
    ∃ a : Form, p = pOf g a := by
  obtain ⟨c, hc⟩ := p
  obtain ⟨a, rfl⟩ := (hc : ∃ a : Form, c = setBeside a)
  exact ⟨a, rfl⟩

theorem what_a_protocol_keeps (g : Unit) (a : Form) :
    kept g (pOf g a) = if value a = true then {()} else ∅ := by
  have e : value (fill (pOf g a).val Form.blank) = value a := Bool.or_false _
  show (if value (fill (pOf g a).val Form.blank) = true then ({()} : Finset Unit) else ∅) = _
  rw [e]

/-- The bill of a protocol is the number of marks left when its arrangement is simplified. -/
theorem the_bill_of_a_protocol_is_the_marks_left_when_its_arrangement_is_simplified (g : Unit)
    (a : Form) : (kept g (pOf g a)).card = marksDrawn (normal (value a)) := by
  rw [what_a_protocol_keeps]
  cases value a <;> rfl

/-- The marks drawn are not the bill: the bill is never more than the marks drawn in the arrangement,
and for two marks side by side it is fewer. -/
theorem the_bill_of_a_protocol_is_no_more_than_the_marks_drawn_in_it_and_can_be_fewer (g : Unit) :
    (∀ a : Form, (kept g (pOf g a)).card ≤ marksDrawn a) ∧
      (kept g (pOf g (Form.beside marked marked))).card < marksDrawn (Form.beside marked marked) := by
  refine ⟨fun a => ?_, ?_⟩
  · rw [the_bill_of_a_protocol_is_the_marks_left_when_its_arrangement_is_simplified]
    exact (the_least_marks_for_each_value a).1
  · rw [the_bill_of_a_protocol_is_the_marks_left_when_its_arrangement_is_simplified]
    decide

/-- A protocol that keeps no record changes no value. -/
theorem a_protocol_that_keeps_no_record_changes_no_value (g : Unit) (p : Pr g)
    (h : kept g p = ∅) (x : Form) : value (fill p.val x) = value x := by
  obtain ⟨a, rfl⟩ := every_protocol_is_the_protocol_of_an_arrangement g p
  rw [what_a_protocol_keeps] at h
  have ha : value a = false := by
    cases hv : value a
    · rfl
    · rw [hv] at h
      exact absurd h (by decide)
  show (value a || value x) = value x
  rw [ha]
  exact Bool.false_or _

/-- A protocol that keeps the record leaves marked whatever it is given, and so whatever a run of steps
makes of what it is given. -/
theorem a_protocol_that_keeps_the_record_leaves_marked_whatever_it_is_given (g : Unit) (p : Pr g)
    (h : kept g p = {()}) :
    (∀ x : Form, value (fill p.val x) = true) ∧
      ∀ (x : Form) (l : List Hole), value (fill p.val (runOf x l)) = true := by
  obtain ⟨a, rfl⟩ := every_protocol_is_the_protocol_of_an_arrangement g p
  rw [what_a_protocol_keeps] at h
  have ha : value a = true := by
    cases hv : value a
    · rw [hv] at h
      exact absurd h (by decide)
    · rfl
  have key : ∀ x : Form, value (fill (pOf g a).val x) = true := by
    intro x
    show (value a || value x) = true
    rw [ha]
    exact Bool.true_or _
  exact ⟨key, fun x l => key (runOf x l)⟩

/-- A protocol keeps the record exactly when it leaves marked whatever it is given. -/
theorem a_protocol_keeps_the_record_exactly_when_it_leaves_marked_whatever_it_is_given (g : Unit)
    (p : Pr g) : kept g p = {()} ↔ ∀ x : Form, value (fill p.val x) = true := by
  constructor
  · intro h
    exact (a_protocol_that_keeps_the_record_leaves_marked_whatever_it_is_given g p h).1
  · intro h
    have hb : value (fill p.val Form.blank) = true := h Form.blank
    show (if value (fill p.val Form.blank) = true then ({()} : Finset Unit) else ∅) = {()}
    rw [if_pos hb]

/-- No protocol takes a mark away: what is given marked is left marked. -/
theorem no_protocol_takes_a_mark_away (g : Unit) (p : Pr g) (x : Form) (hx : value x = true) :
    value (fill p.val x) = true := by
  obtain ⟨a, rfl⟩ := every_protocol_is_the_protocol_of_an_arrangement g p
  show (value a || value x) = true
  rw [hx]
  exact Bool.or_true _

/-- The crossing and the eraser are processes and not protocols, and each changes a value. -/
theorem the_crossing_and_the_eraser_are_not_protocols_and_each_changes_a_value (g : Unit) :
    Hole.under Hole.here ∉ protocols g ∧
      Hole.under (Hole.before Hole.here marked) ∉ protocols g ∧
      (∀ x : Form, value (fill (Hole.under Hole.here) x) ≠ value x) ∧
      value (fill (Hole.under (Hole.before Hole.here marked)) marked) ≠ value marked := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · rintro ⟨a, h⟩
    exact Hole.noConfusion h
  · rintro ⟨a, h⟩
    exact Hole.noConfusion h
  · intro x
    show (!(value x)) ≠ value x
    cases value x <;> decide

/-! ## Part 4. The cost forms -/

theorem the_bill_is_the_number_of_records_kept (g : Unit) (p : Pr g) :
    ((calibration g (wholeRes g p) : NNReal) : ℝ) = ((kept g p).card : ℝ) :=
  NNReal.coe_natCast _

theorem what_is_maintained_is_what_is_kept (g : Unit) (p : Pr g) :
    maint g p = (↑(kept g p) : Set Unit) := rfl

theorem a_sufficient_set_holds_the_record_needed (g : Unit) (p : Pr g) (sigma : Set Unit)
    (d : Dist g) (h : suff g p sigma d) : (↑(({()} : Finset Unit)) : Set Unit) ⊆ sigma := by
  intro r _
  cases r
  exact h

theorem the_record_is_in_the_protocol_of_the_mark (g : Unit) : () ∈ maint g (pOf g marked) := by
  show () ∈ (↑(kept g (pOf g marked)) : Set Unit)
  rw [what_a_protocol_keeps, if_pos (show value marked = true from rfl)]
  exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)

/-- Every family has a protocol that keeps exactly the records the family needs. -/
theorem every_family_has_a_protocol_that_keeps_what_it_needs (g : Unit) (S : Finset (Dist g)) :
    ∃ p : Pr g, kept g p = S.biUnion (fun _ : Dist g => ({()} : Finset Unit)) ∧
      ∀ d ∈ S, ∃ sigma : Set Unit, sigma ⊆ maint g p ∧ suff g p sigma d ∧ uses g p d sigma := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨d0, hd0⟩
  · refine ⟨pOf g Form.blank, ?_, fun d hd => absurd hd (Finset.notMem_empty d)⟩
    rw [what_a_protocol_keeps, Finset.biUnion_empty]
    rfl
  · have hk : kept g (pOf g marked) = S.biUnion (fun _ : Dist g => ({()} : Finset Unit)) := by
      rw [what_a_protocol_keeps, if_pos (show value marked = true from rfl)]
      ext r
      constructor
      · intro hr
        exact Finset.mem_biUnion.mpr ⟨d0, hd0, hr⟩
      · intro _
        exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)
    exact ⟨pOf g marked, hk, fun d _ => ⟨maint g (pOf g marked), fun _ h => h,
      the_record_is_in_the_protocol_of_the_mark g, trivial⟩⟩

/-- Family cost is the number of records the family needs. -/
theorem family_cost_is_the_number_of_records_needed (g : Unit) (S : Finset (Dist g)) :
    fcost g S = ((S.biUnion (fun _ : Dist g => ({()} : Finset Unit))).card : ℝ) :=
  APFPaper1.Source.familyCost_eq_card_of_available (wholeRes g) (calibration g) (maint g)
    (suff g) (uses g) (kept g) (fun _ => {()}) (the_bill_is_the_number_of_records_kept g)
    (what_is_maintained_is_what_is_kept g) (a_sufficient_set_holds_the_record_needed g) S
    (every_family_has_a_protocol_that_keeps_what_it_needs g S)

theorem the_one_distinction_costs_one_record (g : Unit) (d : Dist g) : fcost g {d} = 1 := by
  rw [family_cost_is_the_number_of_records_needed, Finset.singleton_biUnion]
  show (((({()} : Finset Unit)).card : ℕ) : ℝ) = 1
  rw [Finset.card_singleton]
  norm_num

/-- The empty family costs nothing. -/
theorem the_empty_family_costs_nothing (g : Unit) : fcost g ∅ = 0 := by
  rw [family_cost_is_the_number_of_records_needed, Finset.biUnion_empty, Finset.card_empty]
  norm_num

/-- Every family of the world costs no more than the capacity. -/
theorem every_family_costs_no_more_than_the_capacity (g : Unit) (S : Finset (Dist g)) :
    fcost g S ≤ ((cap g : NNReal) : ℝ) := by
  rw [family_cost_is_the_number_of_records_needed]
  have h : (S.biUnion (fun _ : Dist g => ({()} : Finset Unit))).card ≤ 1 :=
    Finset.card_le_one.mpr (fun a _ b _ => Subsingleton.elim a b)
  have h' : (((S.biUnion (fun _ : Dist g => ({()} : Finset Unit))).card : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr h
  show (((S.biUnion (fun _ : Dist g => ({()} : Finset Unit))).card : ℕ) : ℝ) ≤ ((1 : NNReal) : ℝ)
  simpa using h'

/-- At a capacity below one the one distinction is not admissible: the capacity has to be at least
the price of one record. -/
theorem at_a_capacity_below_one_the_one_distinction_is_not_admissible (g : Unit) (d : Dist g)
    (C : ℝ) (hC : C < 1) :
    ¬ APFPaper1.Source.familyAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
      C {d} := by
  rintro ⟨_, h⟩
  have h1 : fcost g {d} = 1 := the_one_distinction_costs_one_record g d
  have h' : fcost g {d} ≤ C := h
  linarith

/-- B05's floor: a support-novel distinction adds a record. -/
theorem a_support_novel_distinction_adds_a_record (g : Unit) (S : Finset (Dist g)) (d : Dist g)
    (hnov : APFPaper1.Source.supportNovel (wholeRes g) (calibration g) (maint g) (suff g)
      (uses g) S d) :
    (1 : ℝ) ≤ fcost g (insert d S) - fcost g S := by
  have hnot : () ∉ S.biUnion (fun _ : Dist g => ({()} : Finset Unit)) := by
    intro hmem
    obtain ⟨eta, heta, h⟩ := hnov
    obtain ⟨p, hk, hp⟩ := every_family_has_a_protocol_that_keeps_what_it_needs g S
    refine h p hp ?_ ⟨maint g p, fun _ hr => hr, ?_⟩
    · have hcS : APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g)
          (uses g) S = ((S.biUnion (fun _ : Dist g => ({()} : Finset Unit))).card : ℝ) :=
        family_cost_is_the_number_of_records_needed g S
      rw [hcS, the_bill_is_the_number_of_records_kept g p, hk]
      linarith
    · show () ∈ (↑(kept g p) : Set Unit)
      rw [hk]
      exact Finset.mem_coe.mpr hmem
  have hc : ((insert d S).biUnion (fun _ : Dist g => ({()} : Finset Unit))).card =
      (S.biUnion (fun _ : Dist g => ({()} : Finset Unit))).card + 1 := by
    rw [Finset.biUnion_insert]
    show ({()} ∪ S.biUnion (fun _ : Dist g => ({()} : Finset Unit))).card = _
    rw [Finset.singleton_union, Finset.card_insert_of_notMem hnot]
  rw [family_cost_is_the_number_of_records_needed, family_cost_is_the_number_of_records_needed, hc]
  push_cast
  linarith

/-! ## Part 5. B06 on the physical domain, at the extensional joint class -/

theorem the_protocol_of_the_mark_keeps_the_record (g : Unit) : kept g (pOf g marked) = {()} := by
  rw [what_a_protocol_keeps, if_pos (show value marked = true from rfl)]

theorem the_world_of_one_place_meets_B06 :
    APFB06.AmendedB06_20260914 follows
      (fun g => APFB06.physicalDomain (follows g) (Delta g)
        (the_distinction_is_fixed_by_what_can_follow g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (follows g) (Delta g) (the_distinction_is_fixed_by_what_can_follow g) t) s))
      wholeRes calibration cap (actualJoint the_distinction_is_fixed_by_what_can_follow) := by
  have hserve : pOf () marked ∈ APFB06.extensionalJoint (maint ())
      (fun p s t => suff () p s
        (APFB06.taskEquiv (follows ()) (Delta ()) (the_distinction_is_fixed_by_what_can_follow ()) t))
      (fun p t s => uses () p
        (APFB06.taskEquiv (follows ()) (Delta ()) (the_distinction_is_fixed_by_what_can_follow ()) t) s)
      (alignA the_distinction_is_fixed_by_what_can_follow).carried := by
    intro t _
    exact ⟨maint () (pOf () marked), fun _ hr => hr, the_record_is_in_the_protocol_of_the_mark (),
      trivial⟩
  have hb : calibration () (wholeRes () (pOf () marked)) ≤ cap () := by
    show (((kept () (pOf () marked)).card : ℕ) : NNReal) ≤ 1
    rw [the_protocol_of_the_mark_keeps_the_record, Finset.card_singleton]
    simp
  refine ⟨⟨(), alignA the_distinction_is_fixed_by_what_can_follow⟩, Set.mem_singleton _, ?_, ?_,
    pOf () marked, hserve, Form.blank, ?_⟩
  · exact Finset.map_nonempty.mpr ⟨theDistinction (), Finset.mem_singleton_self _⟩
  · refine le_trans (sInf_le ⟨pOf () marked, hserve, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr hb
  · show value (Form.beside marked Form.blank) = true
    rfl

/-! ## Part 6. A2 and the one minimum, said of protocols and of what is kept -/

/-- A protocol that serves what the occupant carries keeps the record. -/
theorem a_protocol_that_serves_what_the_occupant_carries_keeps_the_record
    (p : {c : Hole // c ∈ protocols ()})
    (h : APFB07a.Serves (maint ()) (suff ()) (uses ()) heldD p) : kept () p = {()} := by
  obtain ⟨sigma, hs, hsuff, _⟩ := h (theDistinction ()) (Finset.mem_singleton_self _)
  have hmem : () ∈ kept () p := Finset.mem_coe.mp (hs hsuff)
  ext r
  constructor
  · intro _
    exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)
  · intro _
    cases r
    exact hmem

theorem the_protocol_of_the_mark_serves_what_the_occupant_carries_in_budget :
    APFB07a.protocolAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
      ((cap () : NNReal) : ℝ) heldD (pOf () marked) := by
  refine ⟨fun d _ => ⟨maint () (pOf () marked), fun _ hr => hr,
    the_record_is_in_the_protocol_of_the_mark (), trivial⟩, ?_⟩
  show ((calibration () (wholeRes () (pOf () marked)) : NNReal) : ℝ) ≤ ((1 : NNReal) : ℝ)
  rw [the_bill_is_the_number_of_records_kept, the_protocol_of_the_mark_keeps_the_record,
    Finset.card_singleton]
  simp

theorem a_protocol_that_serves_what_the_occupant_carries_bills_one
    (p : {c : Hole // c ∈ protocols ()})
    (h : APFB07a.Serves (maint ()) (suff ()) (uses ()) heldD p) :
    APFB07a.protocolBill (wholeRes ()) (calibration ()) p = 1 := by
  show ((calibration () (wholeRes () p) : NNReal) : ℝ) = 1
  rw [the_bill_is_the_number_of_records_kept,
    a_protocol_that_serves_what_the_occupant_carries_keeps_the_record p h, Finset.card_singleton]
  norm_num

/-- A2 said of protocols: the protocol of the mark is admissible and no admissible protocol bills
less. -/
theorem said_of_protocols_the_protocol_of_the_mark_is_selected :
    APFB07a.A2Selection (Interface := Unit)
      (Configuration := fun g => {c : Hole // c ∈ protocols g})
      (fun _ p => APFB07a.protocolAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ())
        (uses ()) ((cap () : NNReal) : ℝ) heldD p)
      (fun _ p => APFB07a.protocolBill (wholeRes ()) (calibration ()) p)
      (fun _ => pOf () marked) := by
  intro i
  refine ⟨the_protocol_of_the_mark_serves_what_the_occupant_carries_in_budget, fun G hG => ?_⟩
  exact le_of_eq ((a_protocol_that_serves_what_the_occupant_carries_bills_one (pOf () marked)
    the_protocol_of_the_mark_serves_what_the_occupant_carries_in_budget.1).trans
    (a_protocol_that_serves_what_the_occupant_carries_bills_one G hG.1).symm)

/-- Among protocols as drawn the least bill is not at one protocol: the mark, and two marks side by
side, are two protocols and each bills the least. -/
theorem among_protocols_as_drawn_the_least_bill_is_not_at_one_protocol :
    ¬ APFB07b.BWUniqueMinimum (Interface := Unit)
      (Configuration := fun g => {c : Hole // c ∈ protocols g})
      (fun _ p => APFB07a.protocolAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ())
        (uses ()) ((cap () : NNReal) : ℝ) heldD p)
      (fun _ p => APFB07a.protocolBill (wholeRes ()) (calibration ()) p) := by
  intro h
  obtain ⟨G, _, huniq⟩ := h ()
  have hserve2 : APFB07a.Serves (maint ()) (suff ()) (uses ()) heldD
      (pOf () (Form.beside marked marked)) := by
    intro d _
    refine ⟨maint () (pOf () (Form.beside marked marked)), fun _ hr => hr, ?_, trivial⟩
    show () ∈ (↑(kept () (pOf () (Form.beside marked marked))) : Set Unit)
    rw [what_a_protocol_keeps, if_pos (show value (Form.beside marked marked) = true from rfl)]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
  have hadm2 : APFB07a.protocolAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ())
      (uses ()) ((cap () : NNReal) : ℝ) heldD (pOf () (Form.beside marked marked)) := by
    refine ⟨hserve2, ?_⟩
    rw [a_protocol_that_serves_what_the_occupant_carries_bills_one _ hserve2]
    show (1 : ℝ) ≤ ((1 : NNReal) : ℝ)
    simp
  have hleast : ∀ q : {c : Hole // c ∈ protocols ()},
      APFB07a.protocolAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ())
        (uses ()) ((cap () : NNReal) : ℝ) heldD q →
      APFB07b.IsMinimum
        (fun p : {c : Hole // c ∈ protocols ()} => APFB07a.protocolAdmissible (wholeRes ())
          (calibration ()) (maint ()) (suff ()) (uses ()) ((cap () : NNReal) : ℝ) heldD p)
        (fun p => APFB07a.protocolBill (wholeRes ()) (calibration ()) p) q := by
    intro q hq
    refine ⟨hq, fun H hH => ?_⟩
    exact le_of_eq ((a_protocol_that_serves_what_the_occupant_carries_bills_one q hq.1).trans
      (a_protocol_that_serves_what_the_occupant_carries_bills_one H hH.1).symm)
  have h1 := huniq (pOf () marked)
    (hleast _ the_protocol_of_the_mark_serves_what_the_occupant_carries_in_budget)
  have h2 := huniq (pOf () (Form.beside marked marked)) (hleast _ hadm2)
  have e : Hole.after marked Hole.here = Hole.after (Form.beside marked marked) Hole.here :=
    congrArg Subtype.val (h1.trans h2.symm)
  injection e with e1 _
  exact absurd e1 (by decide)

/-- The two protocols of the theorem above are not one up to rearranging either: the mark does not
rearrange to two marks side by side. -/
theorem the_mark_does_not_rearrange_to_two_marks_side_by_side :
    ¬ ArrangementEq marked (Form.beside marked marked) :=
  fun h => absurd (rearranging_changes_no_count_of_marks h) (by decide)

/-- Said of what is kept, there is one minimum: the one record. -/
theorem said_of_what_is_kept_there_is_one_minimum :
    APFB07b.BWUniqueMinimum (Interface := Unit) (Configuration := fun _ => Finset Unit)
      (fun _ K => ∃ p : {c : Hole // c ∈ protocols ()},
        APFB07a.protocolAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ())
          (uses ()) ((cap () : NNReal) : ℝ) heldD p ∧ kept () p = K)
      (fun _ K => (K.card : ℝ)) := by
  intro i
  have hall : ∀ K : Finset Unit, (∃ p : {c : Hole // c ∈ protocols ()},
      APFB07a.protocolAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ())
        (uses ()) ((cap () : NNReal) : ℝ) heldD p ∧ kept () p = K) → K = {()} := by
    rintro K ⟨p, hp, rfl⟩
    exact a_protocol_that_serves_what_the_occupant_carries_keeps_the_record p hp.1
  refine ⟨{()}, ⟨⟨pOf () marked,
    the_protocol_of_the_mark_serves_what_the_occupant_carries_in_budget,
    the_protocol_of_the_mark_keeps_the_record ()⟩, fun H hH => ?_⟩, fun H hH => hall H hH.1⟩
  rw [hall H hH]

/-! ## Part 7. Counted by the marks drawn -/

/-- Counted by the marks drawn, and not by the bill: at each side the simple expression is admissible
and no arrangement on that side has fewer marks. -/
theorem counted_by_the_marks_drawn_the_simple_expression_is_selected :
    APFB07a.A2Selection (Interface := Bool) (Configuration := fun _ => Form)
      (fun v a => value a = v) (fun _ a => ((marksDrawn a : ℕ) : ℝ)) normal := by
  intro v
  refine ⟨by cases v <;> rfl, fun G hG => ?_⟩
  have h := (the_least_marks_for_each_value G).1
  have hG' : value G = v := hG
  rw [hG'] at h
  exact Nat.cast_le.mpr h

/-- Counted by the marks drawn, the least arrangement is not one as drawn: the blank, and two blanks
side by side, are two arrangements on the unmarked side with no mark. -/
theorem counted_by_the_marks_drawn_the_least_arrangement_is_not_one_as_drawn :
    ¬ APFB07b.BWUniqueMinimum (Interface := Bool) (Configuration := fun _ => Form)
      (fun v a => value a = v) (fun _ a => ((marksDrawn a : ℕ) : ℝ)) := by
  intro h
  obtain ⟨G, _, huniq⟩ := h false
  have h1 := huniq Form.blank ⟨rfl, fun H _ => Nat.cast_le.mpr (Nat.zero_le (marksDrawn H))⟩
  have h2 := huniq (Form.beside Form.blank Form.blank)
    ⟨rfl, fun H _ => Nat.cast_le.mpr (Nat.zero_le (marksDrawn H))⟩
  exact absurd (h1.trans h2.symm) (by decide)

/-- Counted by the marks drawn, with arrangements counted as the same when one rearranges to the other,
there is one least arrangement at each side: the simple expression. -/
theorem counted_by_the_marks_drawn_and_up_to_rearranging_there_is_one_least_arrangement :
    APFB07b.BWUniqueMinimum (Interface := Bool) (Configuration := fun _ => UpToRearranging)
      (fun v q => valueUpTo q = v) (fun _ q => ((marksUpTo q : ℕ) : ℝ)) := by
  intro v
  have hv : value (normal v) = v := by cases v <;> rfl
  refine ⟨Quot.mk _ (normal v), ⟨hv, fun H hH => ?_⟩, fun H hH => ?_⟩
  · obtain ⟨a, rfl⟩ := Quot.exists_rep H
    have ha : value a = v := hH
    have h := (the_least_marks_for_each_value a).1
    rw [ha] at h
    exact Nat.cast_le.mpr h
  · obtain ⟨a, rfl⟩ := Quot.exists_rep H
    obtain ⟨hadm, hmin⟩ := hH
    have ha : value a = v := hadm
    have h1 : ((marksDrawn a : ℕ) : ℝ) ≤ ((marksDrawn (normal v) : ℕ) : ℝ) :=
      hmin (Quot.mk _ (normal v)) hv
    have h1' : marksDrawn a ≤ marksDrawn (normal v) := Nat.cast_le.mp h1
    have h2 := the_least_marks_for_each_value a
    rw [ha] at h2
    exact Quot.sound (h2.2.mp (Nat.le_antisymm h1' h2.1))

/-! ## Part 8. Two sentences of B06 as this seat has typed them -/

/-- The world records a distinction one way: the distinction has one record, the same in every
protocol, and a protocol draws it exactly when it keeps that record. -/
theorem the_world_of_one_place_records_a_distinction_one_way (g : Unit) :
    APFPaper1.Source.OneRecordEach (maint g) (suff g) (uses g) := by
  refine ⟨fun _ => {()}, fun p d => ⟨?_, ?_⟩⟩
  · rintro ⟨sigma, hs, hsuff, _⟩ r _
    cases r
    exact hs hsuff
  · intro h
    exact ⟨maint g p, fun _ hr => hr, h (Set.mem_singleton ()), trivial⟩

/-- In the world, to draw the distinction is to keep its record, at epsilon one: keeping the record
draws it, every record kept is the record of something drawn, and the bill is one for each record. -/
theorem in_the_world_of_one_place_drawing_is_keeping_at_epsilon_one (g : Unit) :
    APFPaper1.Source.DrawingIsKeeping (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
      (fun _ => True) (kept g) 1 := by
  have hneed : ∀ S : Finset (Dist g), S.Nonempty →
      ∀ q : Pr g, (∀ d ∈ S, ∃ sigma : Set Unit,
        sigma ⊆ maint g q ∧ suff g q sigma d ∧ uses g q d sigma) → () ∈ maint g q := by
    rintro S ⟨d, hd⟩ q hq
    obtain ⟨sigma, hs, hsuff, _⟩ := hq d hd
    exact hs hsuff
  refine ⟨?_, ?_, one_pos, fun p => rfl, fun p => ?_⟩
  · intro p S h d hd
    exact ⟨maint g p, fun _ hr => hr, h (fun q hq => hneed S ⟨d, hd⟩ q hq), trivial⟩
  · intro p r hr
    cases r
    refine ⟨{theDistinction g}, Finset.singleton_nonempty _, fun _ _ => trivial, ?_, ?_⟩
    · intro d _
      exact ⟨maint g p, fun _ h => h, hr, trivial⟩
    · intro q hq
      exact hneed {theDistinction g} (Finset.singleton_nonempty _) q hq
  · rw [the_bill_is_the_number_of_records_kept, one_mul]

/-! ## Part 9. The declared forms -/

theorem every_combination_of_sides_of_the_one_distinction_is_held (g : Unit) :
    APFB02.EveryCombinationHeld (fun (d : {f : Form → Bool // Delta g f}) (x : Form) => d.val x) := by
  intro S v
  refine ⟨normal (v (theDistinction g)), fun e _ => ?_⟩
  have he : e = theDistinction g := Subtype.ext e.property
  rw [he]
  show value (normal (v (theDistinction g))) = v (theDistinction g)
  cases v (theDistinction g) <;> rfl

/-- The declared forms hold on the supplied data: B01, B02 with its second sentence, the forms of B03
and B05, B04, B06, A2 said of protocols, and the one minimum said of what is kept. -/
theorem the_world_of_one_place_meets_the_declared_forms :
    TheFormsHold the_distinction_is_fixed_by_what_can_follow := by
  have hdesc : ∀ (g : Unit) (f : APFB01.PhysicalState (follows g) → Prop),
      APFB01.Descends (follows g) (fun x : Form => f (APFB01.physicalClass (follows g) x)) :=
    fun g f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨fun g => ⟨hdesc g, hdesc g, hdesc g, hdesc g⟩, ⟨?_, ?_⟩, ?_, ?_, ?_,
    the_world_of_one_place_meets_B06, said_of_protocols_the_protocol_of_the_mark_is_selected,
    said_of_what_is_kept_there_is_one_minimum⟩
  · intro g d
    have e : d.val = value := d.property
    have hne : d.val marked ≠ d.val Form.blank := by
      rw [e]
      decide
    exact ⟨fun x y h => the_distinction_is_fixed_by_what_can_follow g d x y h, ⟨_, _, hne⟩,
      pOf g marked, maint g (pOf g marked), fun _ hr => hr,
      the_record_is_in_the_protocol_of_the_mark g, trivial⟩
  · intro g
    exact every_combination_of_sides_of_the_one_distinction_is_held g
  · intro g d
    show 0 < fcost g {d}
    rw [the_one_distinction_costs_one_record]
    exact one_pos
  · intro g
    exact NNReal.coe_nonneg _
  · intro g
    exact ⟨one_pos, fun S d _ _ _ hnov => a_support_novel_distinction_adds_a_record g S d hnov⟩

end APFMark.OnePlace
