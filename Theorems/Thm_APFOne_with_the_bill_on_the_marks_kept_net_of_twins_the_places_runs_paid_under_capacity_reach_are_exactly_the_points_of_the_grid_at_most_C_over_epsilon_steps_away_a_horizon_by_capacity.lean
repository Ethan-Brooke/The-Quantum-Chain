/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 722; research, record 196)
name: APFOne_with_the_bill_on_the_marks_kept_net_of_twins_the_places_runs_paid_under_capacity_reach_are_exactly_the_points_of_the_grid_at_most_C_over_epsilon_steps_away_a_horizon_by_capacity
title: With the bill on the marks kept net of twins, the places runs paid under capacity reach are exactly the
 points of the grid at most C over epsilon steps away: a horizon by capacity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 10:33 Pacific: "proceed", to step 4 of the plan for deriving the grid.
 Built on rows 1572 (the grid's end with an edge) and 1574 (places as the oriented count of kept marks; the
 occupant's quarter turns as the axis marks), with record 208.
status: PROVED (standard axioms), on the readings named in the note.
statement: in words. Places are read as the oriented count of the marks kept, from a start that keeps nothing; a hop
 draws an axis mark or its twin (rows 1574, 1576, record 208). A run is paid under capacity when, at every place it
 passes, epsilon times the marks kept there, net of twins, is at most C.
 1. At an axis mark, the place a run reaches reads the run's count along that axis.
 2. So the marks a place keeps, net of twins, are its distance from the start: the sum over axes of the size of
    the count.
 3. Every count has a run that reaches it and never goes further from the start than it ends.
 4. A run that keeps nothing is paid (B04: capacity is not below nought), and a paid run less its last hop is paid.
 5. A count is reached by a paid run exactly when epsilon times its distance from the start is at most C.
 6. So paid runs meet every premise of the grid's end with an edge (row 1572): the places they reach sit one to
    one in the grid, the start at nought, and the points reached are exactly those at most C over epsilon steps from
    the start.
 7. With the occupant's quarter turns as the axis marks: the grid of three axes, and the points with epsilon times
    (|x| + |y| + |z|) at most C.
note: What it shows. Step 4 of the plan: with B04's capacity and B06's epsilon a record, the grid's edge is a
 theorem. The places a world can hold are a bounded piece of the grid, the points at most C over epsilon steps
 from the start (an octahedron in three axes): a horizon set by capacity. Nothing comes back with a count, and there is
 no period. The reading of B06 used: what is billed is the marks a place keeps net of twins, so a mark beside its
 twin leaves nothing to pay for (the kept-record sentence with oriented multiplicity). Two other readings give other
 edges and are not typed here: billing every mark drawn, twins included, bounds the length of a run (row 1572,
 statement 4); billing each different record once, with records read place-free (record 208), bounds nothing,
 since there are only six marks. Which reading B06 takes is the author's. Not de Sitter space: the grid world has no
 expansion. Research row: not an installed count change (record 196). No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFOne_TheBillOfAPlaceTheMarksItKeepsNetOfTwinsAndARunPaidUnderCapacityAtEveryPlaceItPasses
import Theorems.Thm_APFOne_places_read_as_the_oriented_count_of_kept_marks_meet_every_premise_of_the_grids_end_record_108s_condition_by_theorem_and_the_occupants_quarter_turns_are_the_axis_marks
import Theorems.Thm_APFOne_the_grids_end_with_an_edge_the_places_runs_that_can_be_made_reach_sit_one_to_one_in_the_grid_a_horizon_by_length_gives_a_bounded_piece_and_a_ring_wider_than_twice_it_meets_it
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open APFOriented APFSib.MobiusOccupant.GridRuns APFOne.PlacesFromMarks

namespace APFOne.CapacityEdge

/-- **1.** At an axis mark, the place a run reaches reads its count along that axis. -/
theorem a_runs_end_at_an_axis_mark_is_its_count {X : Type*} [DecidableEq X] {d : ℕ} (tw : X → X)
    (ax : Fin d → X) (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j)
    (w : List (Fin d × Bool)) (j : Fin d) :
    (w.foldr (markHop tw ax) 0) (ax j) = omult hopBack (runDrawing w) (j, true) := by
  have h := (APFSib.MobiusOccupant.TheRawFormIsAGrid.on_oriented_multiplicities_no_run_with_a_count_comes_back
    tw ax hinj hnt 0 w).1 j
  have e : w.foldr (markHop tw ax) 0 = w.foldr (fun (g : Fin d × Bool) (m : Drawing X) =>
      if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1))) 0 := rfl
  rw [e, h]
  simp

/-- **2.** The marks a place keeps, net of twins, are its distance from the start. -/
theorem the_marks_a_place_keeps_are_its_distance_from_the_start {X : Type*} [DecidableEq X] {d : ℕ}
    (tw : X → X) (ax : Fin d → X) (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j)
    (w : List (Fin d × Bool)) :
    keptMarks ax (w.foldr (markHop tw ax) 0) = l1 (fun j => omult hopBack (runDrawing w) (j, true)) := by
  simp only [keptMarks, l1, a_runs_end_at_an_axis_mark_is_its_count tw ax hinj hnt]

/-- **3.** Every count has a run that reaches it and never goes further than it ends. -/
theorem every_count_has_a_run_that_never_goes_further {d : ℕ} :
    ∀ (n : ℕ) (v : Fin d → ℤ), l1 v = n → ∃ w : List (Fin d × Bool),
      (fun j => omult hopBack (runDrawing w) (j, true)) = v ∧
        ∀ k, l1 (fun j => omult hopBack (runDrawing (w.drop k)) (j, true)) ≤ l1 v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = 0 := by
      funext j
      have := (Finset.sum_eq_zero_iff.mp hv) j (Finset.mem_univ j)
      simpa using this
    subst hv0
    refine ⟨[], ?_, fun k => ?_⟩
    · funext j; simp [omult, runDrawing]
    · simp [omult, runDrawing, l1]
  | succ n ih =>
    intro v hv
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hno
      simp only [not_exists, ne_eq, not_not] at hno
      simp [l1, hno] at hv
    let s : Bool := decide (0 < v i)
    let st : Fin d → ℤ := if s = true then Pi.single i 1 else -Pi.single i 1
    let v' : Fin d → ℤ := v - st
    have hst : (v' i).natAbs + 1 = (v i).natAbs := by
      simp only [v', st, s, Pi.sub_apply]
      by_cases hpos : 0 < v i
      · simp [hpos]; omega
      · simp [hpos]; omega
    have hoff : ∀ j, j ≠ i → v' j = v j := by
      intro j hj
      simp only [v', st, Pi.sub_apply]
      split_ifs <;> simp [hj]
    have hl1 : l1 v' = n := by
      have e1 := Finset.add_sum_erase Finset.univ (fun j => (v' j).natAbs) (Finset.mem_univ i)
      have e2 := Finset.add_sum_erase Finset.univ (fun j => (v j).natAbs) (Finset.mem_univ i)
      have e3 : ∑ j ∈ Finset.univ.erase i, (v' j).natAbs = ∑ j ∈ Finset.univ.erase i, (v j).natAbs :=
        Finset.sum_congr rfl (fun j hj => by rw [hoff j (Finset.ne_of_mem_erase hj)])
      simp only [l1] at hv ⊢
      omega
    obtain ⟨w', hw', hsuf⟩ := ih v' hl1
    refine ⟨(i, s) :: w', ?_, fun k => ?_⟩
    · rw [forward_count_cons, hw']
      simp only [v', st]
      abel
    · cases k with
      | zero =>
        simp only [List.drop_zero]
        rw [forward_count_cons, hw']
        have : st + v' = v := by simp only [v']; abel
        simp only [st] at this
        rw [this]
      | succ k =>
        simp only [List.drop_succ_cons]
        exact le_trans (hsuf k) (by omega)


/-- **4.** A run that keeps nothing is paid. -/
theorem a_run_paid_at_its_start_is_one_that_keeps_nothing {X : Type*} [DecidableEq X] {d : ℕ} (tw : X → X)
    (ax : Fin d → X) (ε C : ℝ) (hC : 0 ≤ C) : Paid tw ax ε C ([] : List (Fin d × Bool)) := by
  intro k
  simp [keptMarks, hC]

/-- **4.** A paid run less its last hop is paid. -/
theorem a_paid_run_less_its_last_hop_is_paid {X : Type*} [DecidableEq X] {d : ℕ} (tw : X → X)
    (ax : Fin d → X) (ε C : ℝ) (h : Fin d × Bool) (w : List (Fin d × Bool)) (hw : Paid tw ax ε C (h :: w)) :
    Paid tw ax ε C w := fun k => by
  have := hw (k + 1)
  simpa only [List.drop_succ_cons] using this

/-- **5.** A count is reached by a paid run exactly when epsilon times its distance is at most C. -/
theorem the_places_paid_runs_reach_are_the_points_under_capacity {X : Type*} [DecidableEq X] {d : ℕ}
    (tw : X → X) (ax : Fin d → X) (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j)
    (ε C : ℝ) (hε : 0 < ε) (v : Fin d → ℤ) :
    (∃ w, Paid tw ax ε C w ∧ (fun j => omult hopBack (runDrawing w) (j, true)) = v) ↔
      ε * (l1 v : ℝ) ≤ C := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have := hw 0
    rwa [List.drop_zero, the_marks_a_place_keeps_are_its_distance_from_the_start tw ax hinj hnt] at this
  · intro hv
    obtain ⟨w, hw, hsuf⟩ := every_count_has_a_run_that_never_goes_further (l1 v) v rfl
    refine ⟨w, fun k => ?_, hw⟩
    rw [the_marks_a_place_keeps_are_its_distance_from_the_start tw ax hinj hnt]
    have h1 : ((l1 fun j => omult hopBack (runDrawing (w.drop k)) (j, true)) : ℝ) ≤ (l1 v : ℝ) := by
      exact_mod_cast hsuf k
    nlinarith

/-- **6.** Paid runs meet the grid's end with an edge; the points reached are those at most C over epsilon steps away. -/
theorem paid_runs_meet_every_premise_of_the_grids_end_with_an_edge {X : Type*} [DecidableEq X] {d : ℕ}
    (tw : X → X) (ax : Fin d → X) (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j)
    (ε C : ℝ) (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ e : {p : Drawing X // ∃ w, Paid tw ax ε C w ∧ w.foldr (markHop tw ax) 0 = p} → (Fin d → ℤ),
      Function.Injective e ∧
      e ⟨0, [], a_run_paid_at_its_start_is_one_that_keeps_nothing tw ax ε C hC, rfl⟩ = 0 ∧
      ∀ v, (∃ p, e p = v) ↔ ε * (l1 v : ℝ) ≤ C := by
  obtain ⟨hrs, h0, hs, hB01, hOM, -⟩ :=
    the_world_of_kept_marks_meets_every_premise_of_the_grids_end tw ax hinj hnt 0
  have hedge : ∀ w w' : List (Fin d × Bool), Paid tw ax ε C w → Paid tw ax ε C w' →
      w.foldr (markHop tw ax) 0 = w'.foldr (markHop tw ax) 0 →
        (fun j => omult hopBack (runDrawing w) (j, true)) = fun j => omult hopBack (runDrawing w') (j, true) := by
    intro w w' _ _ he
    funext j
    have := congrFun he (ax j)
    rwa [a_runs_end_at_an_axis_mark_is_its_count tw ax hinj hnt,
      a_runs_end_at_an_axis_mark_is_its_count tw ax hinj hnt] at this
  obtain ⟨e, he, he0, -, -, himg⟩ :=
    APFOne.GridWithAnEdge.the_places_runs_that_can_be_made_reach_sit_one_to_one_in_the_grid (markHop tw ax) 0
      (fun w => w.foldr (markHop tw ax) 0) (fun w j => omult hopBack (runDrawing w) (j, true)) rfl hrs h0 hs
      (Paid tw ax ε C) (a_run_paid_at_its_start_is_one_that_keeps_nothing tw ax ε C hC)
      (a_paid_run_less_its_last_hop_is_paid tw ax ε C) markRecord hB01
      (fun k w w' _ _ hom => hOM k w w' hom) hedge
  refine ⟨e, he, he0, fun v => ?_⟩
  rw [himg v]
  exact the_places_paid_runs_reach_are_the_points_under_capacity tw ax hinj hnt ε C hε v

open scoped Classical in
/-- **7.** With the occupant's quarter turns: the grid of three axes at most C over epsilon steps away. -/
theorem with_the_occupants_quarter_turns_the_places_under_capacity_are_the_points_of_the_grid_of_three_axes_at_most_C_over_epsilon_steps_away
    (ε C : ℝ) (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ e : {p : Drawing Turn // ∃ w, Paid twin axisMark ε C w ∧ w.foldr (markHop twin axisMark) 0 = p} →
        (Fin 3 → ℤ),
      Function.Injective e ∧ ∀ v, (∃ p, e p = v) ↔ ε * ((v 0).natAbs + (v 1).natAbs + (v 2).natAbs : ℕ) ≤ C := by
  obtain ⟨e, he, -, himg⟩ := paid_runs_meet_every_premise_of_the_grids_end_with_an_edge twin axisMark
    the_occupants_units_are_axis_marks_whose_twins_are_their_inverse_turns.1
    the_occupants_units_are_axis_marks_whose_twins_are_their_inverse_turns.2.1 ε C hε hC
  refine ⟨e, he, fun v => ?_⟩
  rw [himg v]
  simp [l1, Fin.sum_univ_three]
end APFOne.CapacityEdge
