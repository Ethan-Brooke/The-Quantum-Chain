/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_the_world_of_marks_with_wires_as_its_processes_meets_the_declared_forms_it_has_the_same_physical_states_and_the_feed_back_is_a_process_of_the_context_and_no_protocol
title: The world of marks with wires as its processes meets the declared forms on its supplied data; it has the same physical states as the world it is made from; and the feed-back of a mark is a process of the context and no protocol
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 13:35 Pacific time: "do it now". A direction. No ruling. Target T1
 of THE ONE PLAN, first step: "make wires processes of the context and run the forms again".
 CONSULTED FIRST. This seat's pass 203 forms file, read today in the parts that turn on what a process
 is; Parts 2, 3 and 5 to 8 here are its text carried by a script, with Parts 1, 4 and 9 written again.
 This seat's pass 204 file on wires. The other session's note of 09:05 on the four open items, which says
 of one place reading another that "the forms were not rerun with wires on listed places". NOT CONSULTED:
 M1b's five premises on Sib's round page; the codebank.
status: every theorem is said of SUPPLIED data, the world of
 Def_APFMark_TheWorldOfMarksWithWiresAsItsProcesses. The forms are met on that data and certify nothing
 about the physical inputs. That every combination of sides is held is a FIELD of a context: asked, not
 proved. `uses` is `True`: nothing is said of use. A2's formal fidelity is NOT CERTIFIED. THE FORMS ON
 FILE ASK NOTHING OF A PROCESS THAT IS NOT A PROTOCOL beyond its place in what can follow; B06's sentence
 on a process that keeps no record is not among them and is not shown here.
statement: PART 1. What can follow the two probes; two states have the same profile exactly when they
 agree in value at every cell. PART 2. The distinctions. PART 3. B02's second sentence. PART 4. What a
 protocol keeps. PART 5. The cost forms. PART 6. B06 on the physical domain. PART 7. A2 and the one
 minimum. PART 8. The declared forms. PART 9. The same physical states as before; the feed-back is a
 process and no protocol.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheWorldOfMarksWithWiresAsItsProcesses
import Theorems.Thm_APFMark_the_world_of_marks_with_anything_inside_meets_the_declared_forms_whatever_is_drawn_inside_the_marks_when_every_combination_of_sides_is_held
import Theorems.Thm_APFMark_the_feed_back_of_a_mark_into_the_cell_inside_it_is_the_wave_unheld_the_side_turns_over_at_every_step_and_held_by_its_record_the_side_stays_while_the_wave_runs_on_unseen
import Theorems.Thm_APFPaper1_familyCost_count
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFMark.Wired

open LawsOfForm
open APFMark.OnePlace (setBeside)
open APFMark.Places (Row Proc)

/-! ## Part 1. What can follow -/

theorem states_that_agree_in_value_at_every_cell_have_every_side_alike (dims : Nat × Nat)
    (content : Fin (dims.1 + 1) → Expr) (x y : APFMark.Listed.St dims)
    (h1 : ∀ i, value (x.1 i) = value (y.1 i)) (h2 : ∀ j, value (x.2 j) = value (y.2 j))
    (i : Fin (dims.1 + 1)) : sideAt dims content i x = sideAt dims content i y :=
  APFMark.Inside.states_that_agree_in_value_at_every_cell_have_every_side_alike dims content x y
    h1 h2 i

/-- The probe of a listed cell can follow a state exactly when that cell reads marked. -/
theorem the_probe_of_a_listed_cell_can_follow_exactly_when_that_cell_is_marked (g : Ctx)
    (i : Fin (g.dims.1 + 1)) (z : St g) : follows g z (probeListed g i) ↔ value (z.1 i) = true := by
  have e : (APFMark.Inside.runWire g.dims (probeListed g i) z).1 i = z.1 i := by
    show APFMark.Inside.drawCell g.dims z (if i = i then Expr.var i.val else Expr.cross Expr.blank) =
      z.1 i
    rw [if_pos rfl]
    exact APFMark.Inside.a_listed_cell_drawn_is_that_cell g.dims z i
  constructor
  · intro h
    rw [← e]
    exact h.1 i
  · intro h
    refine ⟨fun k => ?_, fun _ => rfl⟩
    by_cases hk : k = i
    · rw [hk, e]
      exact h
    · show value (APFMark.Inside.drawCell g.dims z
        (if k = i then Expr.var i.val else Expr.cross Expr.blank)) = true
      rw [if_neg hk]
      rfl

/-- The probe of a cell off the list can follow a state exactly when that cell reads marked. -/
theorem the_probe_of_a_cell_off_the_list_can_follow_exactly_when_that_cell_is_marked (g : Ctx)
    (j : Fin (g.dims.2 + 1)) (z : St g) :
    follows g z (probeOffList g j) ↔ value (z.2 j) = true := by
  have e : (APFMark.Inside.runWire g.dims (probeOffList g j) z).2 j = z.2 j := by
    show APFMark.Inside.drawCell g.dims z
      (if j = j then Expr.var (g.dims.1 + 1 + j.val) else Expr.cross Expr.blank) = z.2 j
    rw [if_pos rfl]
    exact APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell g.dims z j
  constructor
  · intro h
    rw [← e]
    exact h.2 j
  · intro h
    refine ⟨fun _ => rfl, fun l => ?_⟩
    by_cases hl : l = j
    · rw [hl, e]
      exact h
    · show value (APFMark.Inside.drawCell g.dims z
        (if l = j then Expr.var (g.dims.1 + 1 + j.val) else Expr.cross Expr.blank)) = true
      rw [if_neg hl]
      rfl

/-- Two states have the same profile exactly when they agree in value at every cell. With wires as the
processes there are more things that can follow, and they tell apart exactly the same states. -/
theorem two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell
    (g : Ctx) (x y : St g) :
    follows g x = follows g y ↔
      (∀ i, value (x.1 i) = value (y.1 i)) ∧ ∀ j, value (x.2 j) = value (y.2 j) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hx := the_probe_of_a_listed_cell_can_follow_exactly_when_that_cell_is_marked g i x
      have hy := the_probe_of_a_listed_cell_can_follow_exactly_when_that_cell_is_marked g i y
      rw [h] at hx
      exact Bool.eq_iff_iff.mpr (hx.symm.trans hy)
    · have hx := the_probe_of_a_cell_off_the_list_can_follow_exactly_when_that_cell_is_marked g j x
      have hy := the_probe_of_a_cell_off_the_list_can_follow_exactly_when_that_cell_is_marked g j y
      rw [h] at hx
      exact Bool.eq_iff_iff.mpr (hx.symm.trans hy)
  · rintro ⟨h1, h2⟩
    have hr : APFMark.Inside.cellReads g.dims x = APFMark.Inside.cellReads g.dims y :=
      APFMark.Inside.states_that_agree_in_value_at_every_cell_read_alike g.dims x y h1 h2
    funext w
    show ((∀ i, value (APFMark.Inside.drawCell g.dims x (w.1 i)) = true) ∧
        ∀ j, value (APFMark.Inside.drawCell g.dims x (w.2 j)) = true) =
      ((∀ i, value (APFMark.Inside.drawCell g.dims y (w.1 i)) = true) ∧
        ∀ j, value (APFMark.Inside.drawCell g.dims y (w.2 j)) = true)
    simp only [APFMark.Inside.what_is_drawn_on_a_state_reads_as_the_archives_evaluation, hr]

/-! ## Part 2. The distinctions -/

theorem a_distinction_reads_the_side_of_its_place (g : Ctx) (d : Dist g) :
    d.val = sideAt g.dims g.content (placeOf g d) := Classical.choose_spec d.property

theorem the_distinction_of_a_place_has_that_place (g : Ctx) (i : Fin (g.dims.1 + 1)) :
    placeOf g (dd g i) = i := by
  obtain ⟨z, hz⟩ := g.free (fun j => decide (j = i))
  have h : sideAt g.dims g.content i z = sideAt g.dims g.content (placeOf g (dd g i)) z :=
    congrFun (a_distinction_reads_the_side_of_its_place g (dd g i)) z
  have hi : sideAt g.dims g.content i z = true := (hz i).trans (decide_eq_true rfl)
  have hp : sideAt g.dims g.content (placeOf g (dd g i)) z = decide (placeOf g (dd g i) = i) :=
    hz _
  rw [hi, hp] at h
  exact of_decide_eq_true h.symm

theorem a_distinction_is_the_distinction_of_its_place (g : Ctx) (d : Dist g) :
    d = dd g (placeOf g d) :=
  Subtype.ext (a_distinction_reads_the_side_of_its_place g d)

theorem two_distinctions_of_one_place_are_one (g : Ctx) (d e : Dist g)
    (h : placeOf g d = placeOf g e) : d = e :=
  calc d = dd g (placeOf g d) := a_distinction_is_the_distinction_of_its_place g d
    _ = dd g (placeOf g e) := by rw [h]
    _ = e := (a_distinction_is_the_distinction_of_its_place g e).symm

theorem each_distinction_is_fixed_by_what_can_follow : Respects := by
  intro g d x y h
  have e := a_distinction_reads_the_side_of_its_place g d
  have ex : d.val x = sideAt g.dims g.content (placeOf g d) x := congrFun e x
  have ey : d.val y = sideAt g.dims g.content (placeOf g d) y := congrFun e y
  rw [ex, ey]
  obtain ⟨h1, h2⟩ :=
    (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell g x y).mp h
  exact states_that_agree_in_value_at_every_cell_have_every_side_alike g.dims g.content x y h1 h2 _

/-- A distinction is carried at an interface exactly when its place is one of the carried places. -/
theorem a_distinction_is_carried_exactly_when_its_place_is (g : Ctx)
    (H : Finset (Fin (g.dims.1 + 1))) (d : Dist g) : d ∈ heldOf g H ↔ placeOf g d ∈ H := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    rw [the_distinction_of_a_place_has_that_place]
    exact hi
  · intro h
    exact Finset.mem_image.mpr
      ⟨placeOf g d, h, (a_distinction_is_the_distinction_of_its_place g d).symm⟩

/-! ## Part 3. B02's second sentence -/

/-- Every combination of sides of the distinctions of a context is held by some state. It is the
field of the context, said of the distinctions. -/
theorem every_combination_of_sides_of_the_distinctions_is_held (g : Ctx) :
    APFB02.EveryCombinationHeld
      (fun (d : {f : St g → Bool // Delta g f}) (x : St g) => d.val x) := by
  intro S v
  obtain ⟨z, hz⟩ := g.free (fun i => v (dd g i))
  refine ⟨z, fun e _ => ?_⟩
  have he : e.val z = sideAt g.dims g.content (placeOf g e) z :=
    congrFun (a_distinction_reads_the_side_of_its_place g e) z
  have hv : sideAt g.dims g.content (placeOf g e) z = v (dd g (placeOf g e)) := hz _
  show e.val z = v e
  rw [he, hv, ← a_distinction_is_the_distinction_of_its_place g e]

/-! ## Part 4. The protocols -/

/-- What the wire of a row keeps is what the protocol of that row kept in the earlier world. -/
theorem what_the_wire_of_a_row_keeps (g : Ctx) (a : Row g.dims.1) :
    kept g (pOf g a) = APFMark.Inside.kept g (APFMark.Inside.pOf g a) := by
  unfold kept
  show Finset.univ.filter (fun i => value ((APFMark.Inside.runWire g.dims
      (APFMark.Inside.prWire g.dims a) ((fun _ => Form.blank, fun _ => Form.blank) : St g)).1 i) =
        true) = _
  rw [APFMark.Inside.every_protocol_is_a_wire g a]
  rfl

theorem the_protocol_of_a_set_of_places_keeps_those_places (g : Ctx)
    (T : Finset (Fin (g.dims.1 + 1))) : kept g (pOf g (marksAt g T)) = T :=
  (what_the_wire_of_a_row_keeps g (marksAt g T)).trans
    (APFMark.Inside.the_protocol_of_a_set_of_places_keeps_those_places g T)

/-- Every protocol can follow the state of marks. -/
theorem every_protocol_can_follow_the_row_of_marks (g : Ctx) (p : Pr g) :
    follows g ((fun _ => marked, fun _ => marked) : St g) p.val := by
  obtain ⟨w, a, rfl⟩ := p
  show (∀ i, value ((APFMark.Inside.runWire g.dims (APFMark.Inside.prWire g.dims a)
      ((fun _ => marked, fun _ => marked) : St g)).1 i) = true) ∧
    ∀ j, value ((APFMark.Inside.runWire g.dims (APFMark.Inside.prWire g.dims a)
      ((fun _ => marked, fun _ => marked) : St g)).2 j) = true
  rw [APFMark.Inside.every_protocol_is_a_wire g a]
  exact APFMark.Inside.every_protocol_can_follow_the_row_of_marks g (APFMark.Inside.pOf g a)

/-! ## Part 5. The cost forms -/

theorem the_bill_is_the_number_of_records_kept (g : Ctx) (p : Pr g) :
    ((calibration g (wholeRes g p) : NNReal) : ℝ) = ((kept g p).card : ℝ) :=
  NNReal.coe_natCast _

theorem what_is_maintained_is_what_is_kept (g : Ctx) (p : Pr g) :
    maint g p = (↑(kept g p) : Set (Fin (g.dims.1 + 1))) := rfl

theorem a_sufficient_set_holds_the_record_needed (g : Ctx) (p : Pr g)
    (sigma : Set (Fin (g.dims.1 + 1))) (d : Dist g) (h : suff g p sigma d) :
    (↑(({placeOf g d} : Finset (Fin (g.dims.1 + 1)))) : Set (Fin (g.dims.1 + 1))) ⊆ sigma := by
  intro r hr
  have hr' : r = placeOf g d := Finset.mem_singleton.mp (Finset.mem_coe.mp hr)
  rw [hr']
  exact h

/-- Every family has a protocol that keeps exactly the records the family needs. -/
theorem every_family_has_a_protocol_that_keeps_what_it_needs (g : Ctx) (S : Finset (Dist g)) :
    ∃ p : Pr g, kept g p = S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g.dims.1 + 1)))) ∧
      ∀ d ∈ S, ∃ sigma : Set (Fin (g.dims.1 + 1)),
        sigma ⊆ maint g p ∧ suff g p sigma d ∧ uses g p d sigma := by
  have hk := the_protocol_of_a_set_of_places_keeps_those_places g
    (S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g.dims.1 + 1)))))
  refine ⟨pOf g (marksAt g (S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g.dims.1 + 1)))))), hk,
    fun d hd => ⟨maint g (pOf g (marksAt g (S.biUnion
      (fun d => ({placeOf g d} : Finset (Fin (g.dims.1 + 1))))))), fun _ h => h, ?_, trivial⟩⟩
  show placeOf g d ∈ (↑(kept g (pOf g (marksAt g (S.biUnion
    (fun d => ({placeOf g d} : Finset (Fin (g.dims.1 + 1)))))))) : Set (Fin (g.dims.1 + 1)))
  rw [hk]
  exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_singleton_self _⟩)

/-- Family cost is the number of records the family needs. -/
theorem family_cost_is_the_number_of_records_needed (g : Ctx) (S : Finset (Dist g)) :
    fcost g S = ((S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g.dims.1 + 1))))).card : ℝ) :=
  APFPaper1.Source.familyCost_eq_card_of_available (wholeRes g) (calibration g) (maint g)
    (suff g) (uses g) (kept g) (fun d => {placeOf g d}) (the_bill_is_the_number_of_records_kept g)
    (what_is_maintained_is_what_is_kept g) (a_sufficient_set_holds_the_record_needed g) S
    (every_family_has_a_protocol_that_keeps_what_it_needs g S)

/-- The cost of a family is the number of its distinctions: one record for each, and no record
shared. -/
theorem the_cost_of_a_family_is_the_number_of_its_distinctions (g : Ctx) (S : Finset (Dist g)) :
    fcost g S = (S.card : ℝ) := by
  rw [family_cost_is_the_number_of_records_needed, Finset.biUnion_singleton,
    Finset.card_image_of_injective S (fun d e h => two_distinctions_of_one_place_are_one g d e h)]

theorem one_distinction_costs_one_record (g : Ctx) (d : Dist g) : fcost g {d} = 1 := by
  rw [the_cost_of_a_family_is_the_number_of_its_distinctions, Finset.card_singleton]
  norm_num

/-- Costs add: the cost of two families with no distinction in common is the sum of their costs.
Nothing in this world is paid for jointly. -/
theorem costs_add (g : Ctx) (S T : Finset (Dist g)) (h : Disjoint S T) :
    fcost g (S ∪ T) = fcost g S + fcost g T := by
  rw [the_cost_of_a_family_is_the_number_of_its_distinctions,
    the_cost_of_a_family_is_the_number_of_its_distinctions,
    the_cost_of_a_family_is_the_number_of_its_distinctions, Finset.card_union_of_disjoint h]
  push_cast
  ring

/-- B05's floor: a support-novel distinction adds a record. -/
theorem a_support_novel_distinction_adds_a_record (g : Ctx) (S : Finset (Dist g)) (d : Dist g)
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
        (uses g) S = ((S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g.dims.1 + 1))))).card : ℝ) :=
      family_cost_is_the_number_of_records_needed g S
    rw [hcS, the_bill_is_the_number_of_records_kept g p, hk]
    linarith
  rw [the_cost_of_a_family_is_the_number_of_its_distinctions,
    the_cost_of_a_family_is_the_number_of_its_distinctions, Finset.card_insert_of_notMem hnot]
  push_cast
  linarith

theorem a_set_of_places_is_no_larger_than_the_context (g : Ctx) (T : Finset (Fin (g.dims.1 + 1))) :
    T.card ≤ g.dims.1 + 1 := by
  have h := Finset.card_le_univ T
  rwa [Fintype.card_fin] at h

/-- Every family of a context costs no more than its capacity. -/
theorem every_family_costs_no_more_than_the_capacity (g : Ctx) (S : Finset (Dist g)) :
    fcost g S ≤ ((cap g : NNReal) : ℝ) := by
  rw [family_cost_is_the_number_of_records_needed]
  have h := a_set_of_places_is_no_larger_than_the_context g
    (S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g.dims.1 + 1)))))
  show (((S.biUnion (fun d => ({placeOf g d} : Finset (Fin (g.dims.1 + 1))))).card : ℕ) : ℝ) ≤
    ((((g.dims.1 + 1 : ℕ) : NNReal)) : ℝ)
  exact_mod_cast h

/-- A capacity is a count: a family with more distinctions than a capacity allows is not admissible at
it. -/
theorem a_family_with_more_distinctions_than_a_capacity_is_not_admissible_at_it (g : Ctx)
    (S : Finset (Dist g)) (C : ℝ) (hC : C < (S.card : ℝ)) :
    ¬ APFPaper1.Source.familyAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
      C S := by
  rintro ⟨_, h⟩
  have h1 : fcost g S = (S.card : ℝ) := the_cost_of_a_family_is_the_number_of_its_distinctions g S
  have h' : fcost g S ≤ C := h
  linarith

/-! ## Part 6. B06 on the physical domain, at the extensional joint class -/

theorem a_task_is_carried_exactly_when_its_distinction_is (g : Ctx) (H : Finset (Fin (g.dims.1 + 1)))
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

theorem the_protocol_of_the_carried_places_serves_what_the_occupant_carries (g : Ctx)
    (H : Finset (Fin (g.dims.1 + 1))) :
    APFB07a.Serves (maint g) (suff g) (uses g) (heldOf g H) (pOf g (marksAt g H)) := by
  intro d hd
  refine ⟨maint g (pOf g (marksAt g H)), fun _ h => h, ?_, trivial⟩
  show placeOf g d ∈ (↑(kept g (pOf g (marksAt g H))) : Set (Fin (g.dims.1 + 1)))
  rw [the_protocol_of_a_set_of_places_keeps_those_places]
  exact Finset.mem_coe.mpr ((a_distinction_is_carried_exactly_when_its_place_is g H d).mp hd)

theorem the_protocol_of_the_carried_places_is_in_the_joint_class (g : Ctx)
    (H : Finset (Fin (g.dims.1 + 1))) :
    pOf g (marksAt g H) ∈ APFB06.extensionalJoint (maint g)
      (fun p s t => suff g p s
        (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t))
      (fun p t s => uses g p
        (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t) s)
      (alignOf each_distinction_is_fixed_by_what_can_follow g H).carried := by
  intro t ht
  exact the_protocol_of_the_carried_places_serves_what_the_occupant_carries g H _
    ((a_task_is_carried_exactly_when_its_distinction_is g H t).mp ht)

theorem the_protocol_of_the_carried_places_bills_no_more_than_the_capacity (g : Ctx)
    (H : Finset (Fin (g.dims.1 + 1))) : calibration g (wholeRes g (pOf g (marksAt g H))) ≤ cap g := by
  show (((kept g (pOf g (marksAt g H))).card : ℕ) : NNReal) ≤ ((g.dims.1 + 1 : ℕ) : NNReal)
  rw [the_protocol_of_a_set_of_places_keeps_those_places]
  exact_mod_cast a_set_of_places_is_no_larger_than_the_context g H

theorem the_world_with_wires_as_its_processes_meets_B06 :
    APFB06.AmendedB06_20260914 follows
      (fun g => APFB06.physicalDomain (follows g) (Delta g)
        (each_distinction_is_fixed_by_what_can_follow g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t) s))
      wholeRes calibration cap (actualJoint each_distinction_is_fixed_by_what_can_follow) := by
  refine ⟨⟨plain, alignOf each_distinction_is_fixed_by_what_can_follow plain Finset.univ⟩,
    ⟨plain, Finset.univ, rfl⟩, ?_, ?_, pOf plain (marksAt plain Finset.univ),
    the_protocol_of_the_carried_places_is_in_the_joint_class plain Finset.univ,
    ((fun _ => marked, fun _ => marked) : St plain),
    every_protocol_can_follow_the_row_of_marks plain _⟩
  · exact Finset.map_nonempty.mpr (Finset.univ_nonempty.image (dd plain))
  · refine le_trans (sInf_le ⟨pOf plain (marksAt plain Finset.univ),
      the_protocol_of_the_carried_places_is_in_the_joint_class plain Finset.univ, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr
      (the_protocol_of_the_carried_places_bills_no_more_than_the_capacity plain Finset.univ)

/-! ## Part 7. A2 and the one minimum -/

/-- A protocol that serves what the occupant carries keeps the carried places. -/
theorem a_protocol_that_serves_what_the_occupant_carries_keeps_the_carried_places (g : Ctx)
    (H : Finset (Fin (g.dims.1 + 1))) (p : {c : Pc g // c ∈ protocols g})
    (h : APFB07a.Serves (maint g) (suff g) (uses g) (heldOf g H) p) : H ⊆ kept g p := by
  intro i hi
  obtain ⟨sigma, hs, hsuff, _⟩ := h (dd g i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  have h1 : placeOf g (dd g i) ∈ sigma := hsuff
  rw [the_distinction_of_a_place_has_that_place] at h1
  exact Finset.mem_coe.mp (hs h1)

/-- A protocol that keeps exactly the carried places is admissible and no admissible protocol bills
less. -/
theorem a_protocol_that_keeps_exactly_the_carried_places_bills_the_least (g : Ctx)
    (H : Finset (Fin (g.dims.1 + 1))) (p : {c : Pc g // c ∈ protocols g}) (hk : kept g p = H) :
    APFB07b.IsMinimum
      (fun q : {c : Pc g // c ∈ protocols g} => APFB07a.protocolAdmissible (wholeRes g)
        (calibration g) (maint g) (suff g) (uses g) ((cap g : NNReal) : ℝ) (heldOf g H) q)
      (fun q => APFB07a.protocolBill (wholeRes g) (calibration g) q) p := by
  refine ⟨⟨fun d hd => ⟨maint g p, fun _ h => h, ?_, trivial⟩, ?_⟩, fun G hG => ?_⟩
  · show placeOf g d ∈ (↑(kept g p) : Set (Fin (g.dims.1 + 1)))
    rw [hk]
    exact Finset.mem_coe.mpr ((a_distinction_is_carried_exactly_when_its_place_is g H d).mp hd)
  · show ((calibration g (wholeRes g p) : NNReal) : ℝ) ≤ ((((g.dims.1 + 1 : ℕ) : NNReal)) : ℝ)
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
      (Configuration := fun k => {c : Pc k.1 // c ∈ protocols k.1})
      (fun k p => APFB07a.protocolAdmissible (wholeRes k.1) (calibration k.1) (maint k.1)
        (suff k.1) (uses k.1) ((cap k.1 : NNReal) : ℝ) (heldOf k.1 k.2) p)
      (fun k p => APFB07a.protocolBill (wholeRes k.1) (calibration k.1) p)
      (fun k => pOf k.1 (marksAt k.1 k.2)) := by
  rintro ⟨g, H⟩
  exact a_protocol_that_keeps_exactly_the_carried_places_bills_the_least g H (pOf g (marksAt g H))
    (the_protocol_of_a_set_of_places_keeps_those_places g H)

/-- Said of what is kept, at every interface there is one minimum: the carried places, no more and no
fewer. -/
theorem said_of_what_is_kept_there_is_one_minimum_the_carried_places :
    APFB07b.BWUniqueMinimum (Interface := Iface)
      (Configuration := fun k => Finset (Fin (k.1.dims.1 + 1)))
      (fun k K => ∃ p : {c : Pc k.1 // c ∈ protocols k.1},
        APFB07a.protocolAdmissible (wholeRes k.1) (calibration k.1) (maint k.1)
          (suff k.1) (uses k.1) ((cap k.1 : NNReal) : ℝ) (heldOf k.1 k.2) p ∧ kept k.1 p = K)
      (fun _ K => (K.card : ℝ)) := by
  rintro ⟨g, H⟩
  have hsub : ∀ K : Finset (Fin (g.dims.1 + 1)), (∃ p : {c : Pc g // c ∈ protocols g},
      APFB07a.protocolAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
        ((cap g : NNReal) : ℝ) (heldOf g H) p ∧ kept g p = K) → H ⊆ K := by
    rintro K ⟨p, hp, rfl⟩
    exact a_protocol_that_serves_what_the_occupant_carries_keeps_the_carried_places g H p hp.1
  have hadm : ∃ p : {c : Pc g // c ∈ protocols g},
      APFB07a.protocolAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
        ((cap g : NNReal) : ℝ) (heldOf g H) p ∧ kept g p = H :=
    ⟨pOf g (marksAt g H), (a_protocol_that_keeps_exactly_the_carried_places_bills_the_least g H
      (pOf g (marksAt g H)) (the_protocol_of_a_set_of_places_keeps_those_places g H)).1,
      the_protocol_of_a_set_of_places_keeps_those_places g H⟩
  refine ⟨H, ⟨hadm, fun K hK => ?_⟩, fun K hK => ?_⟩
  · exact Nat.cast_le.mpr (Finset.card_le_card (hsub K hK))
  · have h1 : ((K.card : ℕ) : ℝ) ≤ ((H.card : ℕ) : ℝ) := hK.2 H hadm
    exact (Finset.eq_of_subset_of_card_le (hsub K hK.1) (Nat.cast_le.mp h1)).symm

/-! ## Part 8. The declared forms -/

/-- The declared forms hold on the supplied data, whatever is drawn inside the marks of a context whose
every combination of sides is held: B01, B02 with its second sentence, the forms of B03 and B05, B04,
B06, A2 said of protocols, and the one minimum said of what is kept. -/
theorem the_world_with_wires_as_its_processes_meets_the_declared_forms :
    TheFormsHold each_distinction_is_fixed_by_what_can_follow := by
  have hdesc : ∀ (g : Ctx) (f : APFB01.PhysicalState (follows g) → Prop),
      APFB01.Descends (follows g) (fun x : St g => f (APFB01.physicalClass (follows g) x)) :=
    fun g f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨fun g => ⟨hdesc g, hdesc g, hdesc g, hdesc g⟩, ⟨?_, ?_⟩, ?_, ?_, ?_,
    the_world_with_wires_as_its_processes_meets_B06,
    said_of_protocols_the_protocol_of_the_carried_places_is_selected,
    said_of_what_is_kept_there_is_one_minimum_the_carried_places⟩
  · intro g d
    have e := a_distinction_reads_the_side_of_its_place g d
    obtain ⟨z1, h1⟩ := g.free (fun _ => true)
    obtain ⟨z0, h0⟩ := g.free (fun _ => false)
    have hne : d.val z1 ≠ d.val z0 := by
      have e1 : d.val z1 = true := (congrFun e z1).trans (h1 (placeOf g d))
      have e0 : d.val z0 = false := (congrFun e z0).trans (h0 (placeOf g d))
      rw [e1, e0]
      decide
    refine ⟨fun x y h => each_distinction_is_fixed_by_what_can_follow g d x y h, ⟨_, _, hne⟩,
      pOf g (marksAt g {placeOf g d}), maint g (pOf g (marksAt g {placeOf g d})), fun _ hr => hr, ?_,
      trivial⟩
    show placeOf g d ∈ (↑(kept g (pOf g (marksAt g {placeOf g d}))) : Set (Fin (g.dims.1 + 1)))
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

/-! ## Part 9. The same physical states, and the feed-back -/

/-- Making wires the processes adds no physical state and merges none: two states have the same profile
here exactly when they had the same profile in the world this one is made from. -/
theorem two_states_have_the_same_profile_exactly_when_they_had_it_before (g : Ctx) (x y : St g) :
    follows g x = follows g y ↔ APFMark.Inside.follows g x = APFMark.Inside.follows g y :=
  (two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell g x y).trans
    (APFMark.Inside.two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell
      g x y).symm

/-- The feed-back of a mark is a process of the context and is no protocol: a protocol sets something
beside each listed cell, and the feed-back leaves each listed cell as it is. -/
theorem the_feed_back_is_no_protocol (g : Ctx) (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1)) :
    APFMark.Inside.feedBack g i j ∉ protocols g := by
  rintro ⟨a, h⟩
  have h0 := congrFun (congrArg Prod.fst h) i
  exact Expr.noConfusion h0

end APFMark.Wired
