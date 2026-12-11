/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_the_world_of_several_places_meets_the_declared_forms_costs_add_and_A2_keeps_exactly_what_the_occupant_carries
title: A world made of rows of Spencer-Brown's arrangements, with the places supplied as kept apart, meets the declared forms on its supplied data; every combination of sides of its distinctions is held; the cost of a family is the number of its distinctions; A2 selects a protocol that keeps exactly the carried places; and the one minimum is of what is kept and not of protocols as drawn
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 06:20 Pacific time ("Yes"), given to this seat's question "Shall I
 build the world of several places next?" A direction. No ruling.
 CONSULTED FIRST. Thm_APFMark_the_world_of_one_place_meets_the_declared_forms_... (this seat's, pass 196)
 and Thm_APFPaper6_the_mark_world_meets_the_eight_declared_forms (this seat's, 2026-11-20), whose order
 of proof is followed. Thm_APFPaper1_familyCost_count (this seat's). Thm_APFMark_a_step_with_no_mark_...
 (pass 191) for: what a place left open makes of an arrangement goes by its value.
 Def_APFB07a_ProtocolBinding (this seat's). Def_APFMark_TheWorldOfSeveralPlaces for the data.
status: every theorem is said of SUPPLIED data (Def_APFMark_TheWorldOfSeveralPlaces, where each item is
 named as a typing choice, and above all that the places are kept apart). Nothing here follows from the
 declared forms and nothing here is a statement about every world of them. B03 and B05 are recorded in
 the inputs file as retired as inputs and kept as derived statements; their forms are among those
 checked.
statement: PART 1. Two states have the same profile exactly when they agree in value at every place.
 PART 2. A distinction reads the value at its place; the distinction of a place has that place; two
 distinctions of one place are one; each distinction is fixed by what can follow. PART 3. Every
 combination of sides of the distinctions of a context is held. PART 4. What a protocol keeps; the
 protocol of a set of places keeps those places; where a protocol keeps no record it changes no value;
 where it keeps one it leaves marked whatever it is given; no protocol takes a mark away. PART 5. The
 cost of a family is the number of its distinctions; costs add; the floor; every family costs no more
 than the capacity; a family with more distinctions than a capacity is not admissible at it. PART 6. B06's declared form, at every interface where something is carried.
 PART 7. A protocol that serves what the occupant carries keeps the carried places; said of protocols,
 the protocol of the carried places is selected; said of what is kept there is one minimum, the carried
 places; at every interface two protocols as drawn bill the least. PART 8. The declared forms.
note: A2 (B07a) is among the forms. Its formal fidelity is NOT CERTIFIED. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFMark_TheWorldOfSeveralPlaces
import Theorems.Thm_APFMark_a_step_with_no_mark_changes_no_value_the_least_marks_for_a_value_are_at_the_simple_expression_and_erasing_takes_two_marks
import Theorems.Thm_APFPaper1_familyCost_count
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFMark.Places

open LawsOfForm
open APFMark.OnePlace (setBeside)

/-! ## Part 1. What can follow -/

theorem what_the_process_that_reads_a_place_makes_of_a_state (g : Nat) (i : Fin (g + 1))
    (x : Row g) : follows g x (probeAt g i) ↔ value (x i) = true := by
  constructor
  · intro h
    have hi := h i
    have e : probeAt g i i = Hole.here := if_pos rfl
    rw [e] at hi
    exact hi
  · intro hv j
    by_cases hj : j = i
    · have e : probeAt g i j = Hole.here := if_pos hj
      rw [e, hj]
      exact hv
    · have e : probeAt g i j = setBeside marked := if_neg hj
      rw [e]
      rfl

theorem two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_place
    (g : Nat) (x y : Row g) :
    follows g x = follows g y ↔ ∀ i, value (x i) = value (y i) := by
  constructor
  · intro h i
    have h1 : follows g x (probeAt g i) = follows g y (probeAt g i) := congrFun h (probeAt g i)
    have hx := what_the_process_that_reads_a_place_makes_of_a_state g i x
    have hy := what_the_process_that_reads_a_place_makes_of_a_state g i y
    by_cases hv : value (x i) = true
    · have hyv : value (y i) = true := hy.mp (Eq.mp h1 (hx.mpr hv))
      rw [hv, hyv]
    · have hv' : ¬ value (y i) = true := fun hyv => hv (hx.mp (Eq.mpr h1 (hy.mpr hyv)))
      rw [Bool.not_eq_true] at hv hv'
      rw [hv, hv']
  · intro h
    funext c
    have e : ∀ i, value (fill (c i) (x i)) = value (fill (c i) (y i)) := fun i =>
      what_a_hole_makes_of_an_arrangement_goes_by_its_value (c i) (x i) (y i) (h i)
    exact propext ⟨fun hh i => (e i).symm.trans (hh i), fun hh i => (e i).trans (hh i)⟩

/-! ## Part 2. The distinctions -/

theorem a_distinction_reads_the_value_at_its_place (g : Nat) (d : Dist g) :
    d.val = fun x => value (x (placeOf g d)) := Classical.choose_spec d.property

theorem the_distinction_of_a_place_has_that_place (g : Nat) (i : Fin (g + 1)) :
    placeOf g (dd g i) = i := by
  have h : value (single g i i) = value (single g i (placeOf g (dd g i))) :=
    congrFun (a_distinction_reads_the_value_at_its_place g (dd g i)) (single g i)
  by_contra hne
  have e1 : single g i i = marked := if_pos rfl
  have e2 : single g i (placeOf g (dd g i)) = Form.blank := if_neg hne
  rw [e1, e2] at h
  exact absurd h (by decide)

theorem a_distinction_is_the_distinction_of_its_place (g : Nat) (d : Dist g) :
    d = dd g (placeOf g d) :=
  Subtype.ext (a_distinction_reads_the_value_at_its_place g d)

theorem two_distinctions_of_one_place_are_one (g : Nat) (d e : Dist g)
    (h : placeOf g d = placeOf g e) : d = e :=
  calc d = dd g (placeOf g d) := a_distinction_is_the_distinction_of_its_place g d
    _ = dd g (placeOf g e) := by rw [h]
    _ = e := (a_distinction_is_the_distinction_of_its_place g e).symm

theorem each_distinction_is_fixed_by_what_can_follow : Respects := by
  intro g d x y h
  have e := a_distinction_reads_the_value_at_its_place g d
  have ex : d.val x = value (x (placeOf g d)) := congrFun e x
  have ey : d.val y = value (y (placeOf g d)) := congrFun e y
  rw [ex, ey]
  exact (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_place
    g x y).mp h (placeOf g d)

/-- A distinction is carried at an interface exactly when its place is one of the carried places. -/
theorem a_distinction_is_carried_exactly_when_its_place_is (g : Nat) (H : Finset (Fin (g + 1)))
    (d : Dist g) : d ∈ heldOf g H ↔ placeOf g d ∈ H := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    rw [the_distinction_of_a_place_has_that_place]
    exact hi
  · intro h
    exact Finset.mem_image.mpr
      ⟨placeOf g d, h, (a_distinction_is_the_distinction_of_its_place g d).symm⟩

/-! ## Part 3. B02's second sentence -/

/-- Every combination of sides of the distinctions of a context is held by some state: the places are
kept apart, so each can be drawn as its side asks. -/
theorem every_combination_of_sides_of_the_distinctions_is_held (g : Nat) :
    APFB02.EveryCombinationHeld
      (fun (d : {f : Row g → Bool // Delta g f}) (x : Row g) => d.val x) := by
  intro S v
  refine ⟨fun i => normal (v (dd g i)), fun e _ => ?_⟩
  have he : e.val (fun i => normal (v (dd g i))) = value (normal (v (dd g (placeOf g e)))) :=
    congrFun (a_distinction_reads_the_value_at_its_place g e) _
  show e.val (fun i => normal (v (dd g i))) = v e
  rw [he, ← a_distinction_is_the_distinction_of_its_place g e]
  cases v e <;> rfl

/-! ## Part 4. The protocols -/

theorem what_the_protocol_of_a_row_keeps (g : Nat) (a : Row g) :
    kept g (pOf g a) = Finset.univ.filter (fun i => value (a i) = true) := by
  ext i
  have e : value (fill ((pOf g a).val i) Form.blank) = value (a i) := Bool.or_false _
  show i ∈ Finset.univ.filter (fun i => value (fill ((pOf g a).val i) Form.blank) = true) ↔ _
  rw [Finset.mem_filter, Finset.mem_filter, e]

theorem the_protocol_of_a_set_of_places_keeps_those_places (g : Nat)
    (T : Finset (Fin (g + 1))) : kept g (pOf g (rowOf g T)) = T := by
  rw [what_the_protocol_of_a_row_keeps]
  ext i
  rw [Finset.mem_filter]
  show (i ∈ Finset.univ ∧ value (if i ∈ T then marked else Form.blank) = true) ↔ i ∈ T
  by_cases h : i ∈ T
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => ⟨Finset.mem_univ i, rfl⟩⟩
  · rw [if_neg h]
    exact ⟨fun hh => absurd hh.2 (by decide), fun hh => absurd hh h⟩

theorem every_protocol_is_the_protocol_of_a_row (g : Nat) (p : Pr g) :
    ∃ a : Row g, p = pOf g a := by
  obtain ⟨c, hc⟩ := p
  have hc' : ∀ i, ∃ a : Form, c i = setBeside a := hc
  choose a ha using hc'
  exact ⟨a, Subtype.ext (funext ha)⟩

/-- Where a protocol keeps no record it changes no value. -/
theorem where_a_protocol_keeps_no_record_it_changes_no_value (g : Nat) (p : Pr g)
    (i : Fin (g + 1)) (h : i ∉ kept g p) (x : Form) : value (fill (p.val i) x) = value x := by
  obtain ⟨a, rfl⟩ := every_protocol_is_the_protocol_of_a_row g p
  rw [what_the_protocol_of_a_row_keeps] at h
  have ha : value (a i) = false := by
    cases hv : value (a i)
    · rfl
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩) h
  show (value (a i) || value x) = value x
  rw [ha]
  exact Bool.false_or _

/-- Where a protocol keeps a record it leaves marked whatever it is given. -/
theorem where_a_protocol_keeps_a_record_it_leaves_marked_whatever_it_is_given (g : Nat)
    (p : Pr g) (i : Fin (g + 1)) (h : i ∈ kept g p) (x : Form) :
    value (fill (p.val i) x) = true := by
  obtain ⟨a, rfl⟩ := every_protocol_is_the_protocol_of_a_row g p
  rw [what_the_protocol_of_a_row_keeps] at h
  have ha : value (a i) = true := (Finset.mem_filter.mp h).2
  show (value (a i) || value x) = true
  rw [ha]
  exact Bool.true_or _

/-- A protocol that keeps no record changes no value at any place. -/
theorem a_protocol_that_keeps_no_record_changes_no_value_at_any_place (g : Nat) (p : Pr g)
    (h : kept g p = ∅) (x : Row g) (i : Fin (g + 1)) :
    value (fill (p.val i) (x i)) = value (x i) :=
  where_a_protocol_keeps_no_record_it_changes_no_value g p i
    (by rw [h]; exact Finset.notMem_empty i) (x i)

/-- No protocol takes a mark away at any place. -/
theorem no_protocol_takes_a_mark_away_at_any_place (g : Nat) (p : Pr g) (i : Fin (g + 1))
    (x : Form) (hx : value x = true) : value (fill (p.val i) x) = true := by
  obtain ⟨a, rfl⟩ := every_protocol_is_the_protocol_of_a_row g p
  show (value (a i) || value x) = true
  rw [hx]
  exact Bool.or_true _

/-- Every protocol can follow the row of marks. -/
theorem every_protocol_can_follow_the_row_of_marks (g : Nat) (p : Pr g) :
    follows g (fun _ => marked) p.val :=
  fun i => no_protocol_takes_a_mark_away_at_any_place g p i marked rfl

/-! ## Part 5. The cost forms -/

theorem the_bill_is_the_number_of_records_kept (g : Nat) (p : Pr g) :
    ((calibration g (wholeRes g p) : NNReal) : ℝ) = ((kept g p).card : ℝ) :=
  NNReal.coe_natCast _

theorem what_is_maintained_is_what_is_kept (g : Nat) (p : Pr g) :
    maint g p = (↑(kept g p) : Set (Fin (g + 1))) := rfl

theorem a_sufficient_set_holds_the_record_needed (g : Nat) (p : Pr g)
    (sigma : Set (Fin (g + 1))) (d : Dist g) (h : suff g p sigma d) :
    (↑(({placeOf g d} : Finset (Fin (g + 1)))) : Set (Fin (g + 1))) ⊆ sigma := by
  intro r hr
  have hr' : r = placeOf g d := Finset.mem_singleton.mp (Finset.mem_coe.mp hr)
  rw [hr']
  exact h

/-- Every family has a protocol that keeps exactly the records the family needs. -/
theorem every_family_has_a_protocol_that_keeps_what_it_needs (g : Nat) (S : Finset (Dist g)) :
    ∃ p : Pr g, kept g p = S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g + 1)))) ∧
      ∀ d ∈ S, ∃ sigma : Set (Fin (g + 1)),
        sigma ⊆ maint g p ∧ suff g p sigma d ∧ uses g p d sigma := by
  have hk := the_protocol_of_a_set_of_places_keeps_those_places g
    (S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g + 1)))))
  refine ⟨pOf g (rowOf g (S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g + 1)))))), hk,
    fun d hd => ⟨maint g (pOf g (rowOf g (S.biUnion
      (fun d => ({placeOf g d} : Finset (Fin (g + 1))))))), fun _ h => h, ?_, trivial⟩⟩
  show placeOf g d ∈ (↑(kept g (pOf g (rowOf g (S.biUnion
    (fun d => ({placeOf g d} : Finset (Fin (g + 1)))))))) : Set (Fin (g + 1)))
  rw [hk]
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_singleton_self _⟩)

/-- Family cost is the number of records the family needs. -/
theorem family_cost_is_the_number_of_records_needed (g : Nat) (S : Finset (Dist g)) :
    fcost g S = ((S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g + 1))))).card : ℝ) :=
  APFPaper1.Source.familyCost_eq_card_of_available (wholeRes g) (calibration g) (maint g)
    (suff g) (uses g) (kept g) (fun d => {placeOf g d}) (the_bill_is_the_number_of_records_kept g)
    (what_is_maintained_is_what_is_kept g) (a_sufficient_set_holds_the_record_needed g) S
    (every_family_has_a_protocol_that_keeps_what_it_needs g S)

/-- The cost of a family is the number of its distinctions: one record for each, and no record
shared. -/
theorem the_cost_of_a_family_is_the_number_of_its_distinctions (g : Nat) (S : Finset (Dist g)) :
    fcost g S = (S.card : ℝ) := by
  rw [family_cost_is_the_number_of_records_needed, Finset.biUnion_singleton,
    Finset.card_image_of_injective S (fun d e h => two_distinctions_of_one_place_are_one g d e h)]

theorem one_distinction_costs_one_record (g : Nat) (d : Dist g) : fcost g {d} = 1 := by
  rw [the_cost_of_a_family_is_the_number_of_its_distinctions, Finset.card_singleton]
  norm_num

/-- Costs add: the cost of two families with no distinction in common is the sum of their costs.
Nothing in this world is paid for jointly. -/
theorem costs_add (g : Nat) (S T : Finset (Dist g)) (h : Disjoint S T) :
    fcost g (S ∪ T) = fcost g S + fcost g T := by
  rw [the_cost_of_a_family_is_the_number_of_its_distinctions,
    the_cost_of_a_family_is_the_number_of_its_distinctions,
    the_cost_of_a_family_is_the_number_of_its_distinctions, Finset.card_union_of_disjoint h]
  push_cast
  ring

/-- B05's floor: a support-novel distinction adds a record. -/
theorem a_support_novel_distinction_adds_a_record (g : Nat) (S : Finset (Dist g)) (d : Dist g)
    (hnov : APFPaper1.Source.supportNovel (wholeRes g) (calibration g) (maint g) (suff g)
      (uses g) S d) :
    (1 : ℝ) ≤ fcost g (insert d S) - fcost g S := by
  have hnot : d ∉ S := by
    intro hmem
    obtain ⟨eta, heta, h⟩ := hnov
    obtain ⟨p, hk, hp⟩ := every_family_has_a_protocol_that_keeps_what_it_needs g S
    obtain ⟨sigma, hs, hsuff, _⟩ := hp d hmem
    refine h p hp ?_ ⟨sigma, hs, hsuff⟩
    have hcS : APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g)
        (uses g) S = ((S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g + 1))))).card : ℝ) :=
      family_cost_is_the_number_of_records_needed g S
    rw [hcS, the_bill_is_the_number_of_records_kept g p, hk]
    linarith
  rw [the_cost_of_a_family_is_the_number_of_its_distinctions,
    the_cost_of_a_family_is_the_number_of_its_distinctions, Finset.card_insert_of_notMem hnot]
  push_cast
  linarith

theorem a_set_of_places_is_no_larger_than_the_context (g : Nat) (T : Finset (Fin (g + 1))) :
    T.card ≤ g + 1 := by
  have h := Finset.card_le_univ T
  rwa [Fintype.card_fin] at h

/-- Every family of a context costs no more than its capacity. -/
theorem every_family_costs_no_more_than_the_capacity (g : Nat) (S : Finset (Dist g)) :
    fcost g S ≤ ((cap g : NNReal) : ℝ) := by
  rw [family_cost_is_the_number_of_records_needed]
  have h := a_set_of_places_is_no_larger_than_the_context g
    (S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g + 1)))))
  show (((S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g + 1))))).card : ℕ) : ℝ) ≤
    ((((g + 1 : ℕ) : NNReal)) : ℝ)
  exact_mod_cast h

/-- A capacity is a count: a family with more distinctions than a capacity allows is not admissible at
it. -/
theorem a_family_with_more_distinctions_than_a_capacity_is_not_admissible_at_it (g : Nat)
    (S : Finset (Dist g)) (C : ℝ) (hC : C < (S.card : ℝ)) :
    ¬ APFPaper1.Source.familyAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
      C S := by
  rintro ⟨_, h⟩
  have h1 : fcost g S = (S.card : ℝ) := the_cost_of_a_family_is_the_number_of_its_distinctions g S
  have h' : fcost g S ≤ C := h
  linarith

/-! ## Part 6. B06 on the physical domain, at the extensional joint class -/

theorem a_task_is_carried_exactly_when_its_distinction_is (g : Nat) (H : Finset (Fin (g + 1)))
    (t : APFB06.Task (follows g) (APFB06.physicalDomain (follows g) (Delta g)
      (each_distinction_is_fixed_by_what_can_follow g))) :
    t ∈ (alignOf each_distinction_is_fixed_by_what_can_follow g H).carried ↔
      APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t ∈
        heldOf g H := by
  constructor
  · intro ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    show (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g))
      ((APFB06.taskEquiv (follows g) (Delta g)
        (each_distinction_is_fixed_by_what_can_follow g)).symm d) ∈ heldOf g H
    rw [Equiv.apply_symm_apply]
    exact hd
  · intro ht
    exact Finset.mem_map.mpr
      ⟨APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t,
        ht, Equiv.symm_apply_apply _ t⟩

theorem the_protocol_of_the_carried_places_serves_what_the_occupant_carries (g : Nat)
    (H : Finset (Fin (g + 1))) :
    APFB07a.Serves (maint g) (suff g) (uses g) (heldOf g H) (pOf g (rowOf g H)) := by
  intro d hd
  refine ⟨maint g (pOf g (rowOf g H)), fun _ h => h, ?_, trivial⟩
  show placeOf g d ∈ (↑(kept g (pOf g (rowOf g H))) : Set (Fin (g + 1)))
  rw [the_protocol_of_a_set_of_places_keeps_those_places]
  exact Finset.mem_coe.mpr ((a_distinction_is_carried_exactly_when_its_place_is g H d).mp hd)

theorem the_protocol_of_the_carried_places_is_in_the_joint_class (g : Nat)
    (H : Finset (Fin (g + 1))) :
    pOf g (rowOf g H) ∈ APFB06.extensionalJoint (maint g)
      (fun p s t => suff g p s
        (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t))
      (fun p t s => uses g p
        (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t) s)
      (alignOf each_distinction_is_fixed_by_what_can_follow g H).carried := by
  intro t ht
  exact the_protocol_of_the_carried_places_serves_what_the_occupant_carries g H _
    ((a_task_is_carried_exactly_when_its_distinction_is g H t).mp ht)

theorem the_protocol_of_the_carried_places_bills_no_more_than_the_capacity (g : Nat)
    (H : Finset (Fin (g + 1))) : calibration g (wholeRes g (pOf g (rowOf g H))) ≤ cap g := by
  show (((kept g (pOf g (rowOf g H))).card : ℕ) : NNReal) ≤ ((g + 1 : ℕ) : NNReal)
  rw [the_protocol_of_a_set_of_places_keeps_those_places]
  exact_mod_cast a_set_of_places_is_no_larger_than_the_context g H

theorem the_world_of_several_places_meets_B06 :
    APFB06.AmendedB06_20260914 follows
      (fun g => APFB06.physicalDomain (follows g) (Delta g)
        (each_distinction_is_fixed_by_what_can_follow g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t) s))
      wholeRes calibration cap (actualJoint each_distinction_is_fixed_by_what_can_follow) := by
  refine ⟨⟨1, alignOf each_distinction_is_fixed_by_what_can_follow 1 Finset.univ⟩,
    ⟨1, Finset.univ, rfl⟩, ?_, ?_, pOf 1 (rowOf 1 Finset.univ),
    the_protocol_of_the_carried_places_is_in_the_joint_class 1 Finset.univ, fun _ => marked,
    every_protocol_can_follow_the_row_of_marks 1 _⟩
  · exact Finset.map_nonempty.mpr (Finset.univ_nonempty.image (dd 1))
  · refine le_trans (sInf_le ⟨pOf 1 (rowOf 1 Finset.univ),
      the_protocol_of_the_carried_places_is_in_the_joint_class 1 Finset.univ, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr
      (the_protocol_of_the_carried_places_bills_no_more_than_the_capacity 1 Finset.univ)

/-! ## Part 7. A2 and the one minimum -/

/-- A protocol that serves what the occupant carries keeps the carried places. -/
theorem a_protocol_that_serves_what_the_occupant_carries_keeps_the_carried_places (g : Nat)
    (H : Finset (Fin (g + 1))) (p : {c : Proc g // c ∈ protocols g})
    (h : APFB07a.Serves (maint g) (suff g) (uses g) (heldOf g H) p) : H ⊆ kept g p := by
  intro i hi
  obtain ⟨sigma, hs, hsuff, _⟩ := h (dd g i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have h1 : placeOf g (dd g i) ∈ sigma := hsuff
  rw [the_distinction_of_a_place_has_that_place] at h1
  exact Finset.mem_coe.mp (hs h1)

/-- A protocol that keeps exactly the carried places is admissible and no admissible protocol bills
less. -/
theorem a_protocol_that_keeps_exactly_the_carried_places_bills_the_least (g : Nat)
    (H : Finset (Fin (g + 1))) (p : {c : Proc g // c ∈ protocols g}) (hk : kept g p = H) :
    APFB07b.IsMinimum
      (fun q : {c : Proc g // c ∈ protocols g} => APFB07a.protocolAdmissible (wholeRes g)
        (calibration g) (maint g) (suff g) (uses g) ((cap g : NNReal) : ℝ) (heldOf g H) q)
      (fun q => APFB07a.protocolBill (wholeRes g) (calibration g) q) p := by
  refine ⟨⟨fun d hd => ⟨maint g p, fun _ h => h, ?_, trivial⟩, ?_⟩, fun G hG => ?_⟩
  · show placeOf g d ∈ (↑(kept g p) : Set (Fin (g + 1)))
    rw [hk]
    exact Finset.mem_coe.mpr ((a_distinction_is_carried_exactly_when_its_place_is g H d).mp hd)
  · show ((calibration g (wholeRes g p) : NNReal) : ℝ) ≤ ((((g + 1 : ℕ) : NNReal)) : ℝ)
    rw [the_bill_is_the_number_of_records_kept, hk]
    exact_mod_cast a_set_of_places_is_no_larger_than_the_context g H
  · show ((calibration g (wholeRes g p) : NNReal) : ℝ) ≤ ((calibration g (wholeRes g G) : NNReal) : ℝ)
    rw [the_bill_is_the_number_of_records_kept, the_bill_is_the_number_of_records_kept, hk]
    exact Nat.cast_le.mpr (Finset.card_le_card
      (a_protocol_that_serves_what_the_occupant_carries_keeps_the_carried_places g H G hG.1))

/-- A2 said of protocols: at every interface the protocol of the carried places is admissible and no
admissible protocol bills less. It keeps no record the occupant does not carry. -/
theorem said_of_protocols_the_protocol_of_the_carried_places_is_selected :
    APFB07a.A2Selection (Interface := Iface)
      (Configuration := fun k => {c : Proc k.1 // c ∈ protocols k.1})
      (fun k p => APFB07a.protocolAdmissible (wholeRes k.1) (calibration k.1) (maint k.1)
        (suff k.1) (uses k.1) ((cap k.1 : NNReal) : ℝ) (heldOf k.1 k.2) p)
      (fun k p => APFB07a.protocolBill (wholeRes k.1) (calibration k.1) p)
      (fun k => pOf k.1 (rowOf k.1 k.2)) := by
  rintro ⟨g, H⟩
  exact a_protocol_that_keeps_exactly_the_carried_places_bills_the_least g H (pOf g (rowOf g H))
    (the_protocol_of_a_set_of_places_keeps_those_places g H)

/-- Said of what is kept, at every interface there is one minimum: the carried places, no more and no
fewer. -/
theorem said_of_what_is_kept_there_is_one_minimum_the_carried_places :
    APFB07b.BWUniqueMinimum (Interface := Iface)
      (Configuration := fun k => Finset (Fin (k.1 + 1)))
      (fun k K => ∃ p : {c : Proc k.1 // c ∈ protocols k.1},
        APFB07a.protocolAdmissible (wholeRes k.1) (calibration k.1) (maint k.1)
          (suff k.1) (uses k.1) ((cap k.1 : NNReal) : ℝ) (heldOf k.1 k.2) p ∧ kept k.1 p = K)
      (fun _ K => (K.card : ℝ)) := by
  rintro ⟨g, H⟩
  have hsub : ∀ K : Finset (Fin (g + 1)), (∃ p : {c : Proc g // c ∈ protocols g},
      APFB07a.protocolAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
        ((cap g : NNReal) : ℝ) (heldOf g H) p ∧ kept g p = K) → H ⊆ K := by
    rintro K ⟨p, hp, rfl⟩
    exact a_protocol_that_serves_what_the_occupant_carries_keeps_the_carried_places g H p hp.1
  have hadm : ∃ p : {c : Proc g // c ∈ protocols g},
      APFB07a.protocolAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
        ((cap g : NNReal) : ℝ) (heldOf g H) p ∧ kept g p = H :=
    ⟨pOf g (rowOf g H), (a_protocol_that_keeps_exactly_the_carried_places_bills_the_least g H
      (pOf g (rowOf g H)) (the_protocol_of_a_set_of_places_keeps_those_places g H)).1,
      the_protocol_of_a_set_of_places_keeps_those_places g H⟩
  refine ⟨H, ⟨hadm, fun K hK => ?_⟩, fun K hK => ?_⟩
  · exact Nat.cast_le.mpr (Finset.card_le_card (hsub K hK))
  · have h1 : ((K.card : ℕ) : ℝ) ≤ ((H.card : ℕ) : ℝ) := hK.2 H hadm
    exact (Finset.eq_of_subset_of_card_le (hsub K hK.1) (Nat.cast_le.mp h1)).symm

/-- At every interface two protocols as drawn bill the least: the protocol of the carried places, and
the same with a blank set beside each of its arrangements. -/
theorem at_every_interface_two_protocols_as_drawn_bill_the_least (g : Nat)
    (H : Finset (Fin (g + 1))) :
    ∃ p q : {c : Proc g // c ∈ protocols g}, p ≠ q ∧
      APFB07b.IsMinimum
        (fun q : {c : Proc g // c ∈ protocols g} => APFB07a.protocolAdmissible (wholeRes g)
          (calibration g) (maint g) (suff g) (uses g) ((cap g : NNReal) : ℝ) (heldOf g H) q)
        (fun q => APFB07a.protocolBill (wholeRes g) (calibration g) q) p ∧
      APFB07b.IsMinimum
        (fun q : {c : Proc g // c ∈ protocols g} => APFB07a.protocolAdmissible (wholeRes g)
          (calibration g) (maint g) (suff g) (uses g) ((cap g : NNReal) : ℝ) (heldOf g H) q)
        (fun q => APFB07a.protocolBill (wholeRes g) (calibration g) q) q := by
  have hk2 : kept g (pOf g (fun i => Form.beside (rowOf g H i) Form.blank)) = H := by
    have h1 : kept g (pOf g (fun i => Form.beside (rowOf g H i) Form.blank)) =
        kept g (pOf g (rowOf g H)) := by
      rw [what_the_protocol_of_a_row_keeps, what_the_protocol_of_a_row_keeps]
      apply Finset.filter_congr
      intro i _
      have e : value (Form.beside (rowOf g H i) Form.blank) = value (rowOf g H i) :=
        Bool.or_false _
      show value (Form.beside (rowOf g H i) Form.blank) = true ↔ value (rowOf g H i) = true
      rw [e]
    rw [h1, the_protocol_of_a_set_of_places_keeps_those_places]
  refine ⟨pOf g (rowOf g H), pOf g (fun i => Form.beside (rowOf g H i) Form.blank), ?_,
    a_protocol_that_keeps_exactly_the_carried_places_bills_the_least g H _
      (the_protocol_of_a_set_of_places_keeps_those_places g H),
    a_protocol_that_keeps_exactly_the_carried_places_bills_the_least g H _ hk2⟩
  intro e
  have e0 : setBeside (rowOf g H 0) = setBeside (Form.beside (rowOf g H 0) Form.blank) :=
    congrFun (congrArg Subtype.val e) 0
  have e1 : Hole.after (rowOf g H 0) Hole.here =
      Hole.after (Form.beside (rowOf g H 0) Form.blank) Hole.here := e0
  injection e1 with e2 _
  have e3 : (if (0 : Fin (g + 1)) ∈ H then marked else Form.blank) =
      Form.beside (if (0 : Fin (g + 1)) ∈ H then marked else Form.blank) Form.blank := e2
  by_cases h0 : (0 : Fin (g + 1)) ∈ H
  · rw [if_pos h0] at e3
    exact absurd e3 (by decide)
  · rw [if_neg h0] at e3
    exact absurd e3 (by decide)

/-- So among protocols as drawn the least bill is not at one protocol. -/
theorem among_protocols_as_drawn_the_least_bill_is_not_at_one_protocol :
    ¬ APFB07b.BWUniqueMinimum (Interface := Iface)
      (Configuration := fun k => {c : Proc k.1 // c ∈ protocols k.1})
      (fun k p => APFB07a.protocolAdmissible (wholeRes k.1) (calibration k.1) (maint k.1)
        (suff k.1) (uses k.1) ((cap k.1 : NNReal) : ℝ) (heldOf k.1 k.2) p)
      (fun k p => APFB07a.protocolBill (wholeRes k.1) (calibration k.1) p) := by
  intro h
  obtain ⟨G, _, huniq⟩ := h ⟨0, ∅⟩
  obtain ⟨p, q, hne, hp, hq⟩ := at_every_interface_two_protocols_as_drawn_bill_the_least 0 ∅
  exact hne ((huniq p hp).trans (huniq q hq).symm)

/-! ## Part 8. The declared forms -/

/-- The declared forms hold on the supplied data: B01, B02 with its second sentence, the forms of B03
and B05, B04, B06, A2 said of protocols, and the one minimum said of what is kept. -/
theorem the_world_of_several_places_meets_the_declared_forms :
    TheFormsHold each_distinction_is_fixed_by_what_can_follow := by
  have hdesc : ∀ (g : Nat) (f : APFB01.PhysicalState (follows g) → Prop),
      APFB01.Descends (follows g) (fun x : Row g => f (APFB01.physicalClass (follows g) x)) :=
    fun g f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨fun g => ⟨hdesc g, hdesc g, hdesc g, hdesc g⟩, ⟨?_, ?_⟩, ?_, ?_, ?_,
    the_world_of_several_places_meets_B06,
    said_of_protocols_the_protocol_of_the_carried_places_is_selected,
    said_of_what_is_kept_there_is_one_minimum_the_carried_places⟩
  · intro g d
    have e := a_distinction_reads_the_value_at_its_place g d
    have hne : d.val (single g (placeOf g d)) ≠ d.val (fun _ => Form.blank) := by
      have e1 : d.val (single g (placeOf g d)) = value (single g (placeOf g d) (placeOf g d)) :=
        congrFun e _
      have e2 : d.val (fun _ => Form.blank) = value Form.blank := congrFun e _
      have e3 : single g (placeOf g d) (placeOf g d) = marked := if_pos rfl
      rw [e1, e2, e3]
      decide
    refine ⟨fun x y h => each_distinction_is_fixed_by_what_can_follow g d x y h, ⟨_, _, hne⟩,
      pOf g (rowOf g {placeOf g d}), maint g (pOf g (rowOf g {placeOf g d})), fun _ hr => hr, ?_,
      trivial⟩
    show placeOf g d ∈ (↑(kept g (pOf g (rowOf g {placeOf g d}))) : Set (Fin (g + 1)))
    rw [the_protocol_of_a_set_of_places_keeps_those_places]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
  · intro g
    exact every_combination_of_sides_of_the_distinctions_is_held g
  · intro g d
    show 0 < fcost g {d}
    rw [one_distinction_costs_one_record]
    exact one_pos
  · intro g
    exact NNReal.coe_nonneg _
  · intro g
    exact ⟨one_pos, fun S d _ _ _ hnov => a_support_novel_distinction_adds_a_record g S d hnov⟩

end APFMark.Places
