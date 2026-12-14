/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 720; research, record 196)
name: APFOne_places_read_as_the_oriented_count_of_kept_marks_meet_every_premise_of_the_grids_end_record_108s_condition_by_theorem_and_the_occupants_quarter_turns_are_the_axis_marks
title: Places read as the oriented count of kept marks meet every premise of the grid's end, record 108's condition
 by theorem; and the occupant's quarter turns are the axis marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 10:12 Pacific: "yes", to steps 1 and 2 of the plan of 10:11 for
 deriving the grid. Built on Sib's row 1039, row 877 (the grid's end without ruling A) and row 425 (three axes).
status: PROVED (standard axioms), on the readings named in the note.
statement: in words. A place keeps marks; what it keeps is read by oriented multiplicity (a mark beside its twin
 leaves nothing), and a record of a place reads one mark's oriented multiplicity there. A hop forward draws an
 axis's mark, a hop back its twin (row 1039's hop).
 1. Two places agree on every record exactly when what they keep has one oriented count.
 2. A run's end is the start plus, for each axis, the run's count times that axis mark's oriented multiplicity.
 3. (Step 1.) This world meets every premise of the grid's end, row 877: hop by hop, the count, B01 (records
    tell places apart), the sentence at runs (runs of one oriented multiplicity end alike), and record 108's
    condition (no run with a count comes back), the last by theorem (row 1039, statement 3).
 4. So the places runs reach are the grid of d axes, the start at nought, each hop a unit step (row 877).
 5. (Step 2.) The occupant's three units are the axis marks: no two the same, none another's twin; a mark's twin is
    its reverse, and the reverse of an axis mark is its inverse turn. The six quarter turns of the grid's product
    are exactly the three axis marks and their twins.
 6. So with the occupant's quarter turns as the axis marks, the places runs reach are the grid of three axes.
note: What it rests on. Three readings, none ruled. (R1) A place's records are the marks it keeps: record 124 read
 both ways (a kept record is a mark that stays drawn, and a mark that stays drawn is a kept record). (R2) Records
 read what is kept by oriented multiplicity: the basement's sentence said of records. (R3) A record reads each
 mark's oriented multiplicity: R1's second half read through R2. And one premise, not derived: a hop draws one
 axis mark (step 3 of the plan; the grid world's own making keeps a record of its place, not of an axis mark). Under
 these, record 108's condition is a theorem, not a premise. This does not take record 107 out of the count: nothing
 here identifies a place with the family of contexts at a point. Research row: not an installed count change
 (record 196). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_PlacesReadAsTheOrientedCountOfKeptMarksAHopDrawingAnAxisMarkAndTheOccupantsQuarterTurnsAsAxisMarksWithTheirReversesAsTwins
import Theorems.Thm_APFSib_the_raw_forms_arithmetic_is_a_grid_a_place_read_as_the_oriented_multiplicity_drawn_a_hop_drawing_one_mark_forward_or_its_twin_back_meets_both_laws_and_record_108
import Theorems.Thm_APFSib_the_grids_end_holds_without_ruling_A_the_rule_at_each_place_is_named_by_no_other_premise_and_not_in_the_conclusion_so_its_premise_does_no_work
import Theorems.Thm_APFPaper6_three_axes_no_product_on_four_whole_parts_has_four_quarter_turns_square_to_one_another_so_at_most_three_axes_and_exactly_three_where_any_two_make_a_third
import Mathlib.Tactic.FinCases

set_option autoImplicit false

open APFOriented APFSib.MobiusOccupant.GridRuns

namespace APFOne.PlacesFromMarks

/-- **1.** Two places agree on every record exactly when what they keep has one oriented count. -/
theorem records_tell_places_apart_exactly_by_their_oriented_count {X : Type*} (tw : X → X) (c c' : Drawing X) :
    (∀ k : X × ℤ, markRecord k (omult tw c) = markRecord k (omult tw c')) ↔ omult tw c = omult tw c' := by
  constructor
  · intro h
    funext x
    have := h (x, omult tw c x)
    simp only [markRecord, decide_true] at this
    exact (of_decide_eq_true this.symm).symm
  · intro h k
    rw [h]

/-- **2.** A run's end is the start plus its count, axis by axis. -/
theorem a_runs_end_is_the_start_plus_its_count {X : Type*} [DecidableEq X] {d : ℕ} (tw : X → X)
    (ax : Fin d → X) (m₀ : Drawing X) (w : List (Fin d × Bool)) (x : X) :
    (w.foldr (markHop tw ax) m₀) x =
      m₀ x + ∑ i, omult hopBack (runDrawing w) (i, true) * omult tw (once (ax i)) x := by
  induction w with
  | nil => simp [omult, runDrawing]
  | cons g w ih =>
    have hc := fun i => congrFun (forward_count_cons g w) i
    simp only [List.foldr_cons]
    simp only [hc, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    obtain ⟨j, s⟩ := g
    cases s
    · simp only [markHop, Bool.false_eq_true, if_false, Pi.sub_apply, ih, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      ring
    · simp only [markHop, if_true, Pi.add_apply, ih, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ]
      ring

/-- **5.** The occupant's three units as axis marks: no two the same, none another's twin, a twin's twin is the
mark, and the twin of an axis mark is its inverse turn. -/
theorem the_occupants_units_are_axis_marks_whose_twins_are_their_inverse_turns :
    Function.Injective axisMark ∧ (∀ i j, twin (axisMark i) ≠ axisMark j) ∧ (∀ u, twin (twin u) = u) ∧
      (∀ i, axisMark i * twin (axisMark i) = 1) := by
  refine ⟨?_, ?_, fun u => neg_neg u, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [axisMark, QuaternionAlgebra.ext_iff]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [twin, axisMark, QuaternionAlgebra.ext_iff]
  · intro i
    fin_cases i <;> ext <;> simp [twin, axisMark]

/-- **5.** The six quarter turns of the grid's product are the three axis marks and their twins. -/
theorem the_quarter_turns_are_exactly_the_axis_marks_and_their_twins (u : Turn) :
    u * u = -1 ↔ ∃ i, u = axisMark i ∨ u = twin (axisMark i) := by
  constructor
  · intro h
    rcases APFPaper6.ThreeAxes.under_the_grids_product_a_quarter_turn_is_one_of_six_the_three_units_and_their_reverses u h with
      e | e | e | e | e | e
    · exact ⟨0, Or.inl (by rw [e]; rfl)⟩
    · exact ⟨0, Or.inr (by rw [e]; ext <;> simp [twin, axisMark])⟩
    · exact ⟨1, Or.inl (by rw [e]; rfl)⟩
    · exact ⟨1, Or.inr (by rw [e]; ext <;> simp [twin, axisMark])⟩
    · exact ⟨2, Or.inl (by rw [e]; rfl)⟩
    · exact ⟨2, Or.inr (by rw [e]; ext <;> simp [twin, axisMark])⟩
  · rintro ⟨i, rfl | rfl⟩ <;> fin_cases i <;> ext <;> simp [twin, axisMark]


/-- **3.** Places read as the oriented count of kept marks meet every premise of row 877, record 108's
condition by theorem. -/
theorem the_world_of_kept_marks_meets_every_premise_of_the_grids_end {X : Type*} [DecidableEq X] {d : ℕ}
    (tw : X → X) (ax : Fin d → X) (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j)
    (m₀ : Drawing X) :
    (∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      (h :: w).foldr (markHop tw ax) m₀ = markHop tw ax h (w.foldr (markHop tw ax) m₀)) ∧
    ((fun i => omult hopBack (runDrawing ([] : List (Fin d × Bool))) (i, true)) = 0) ∧
    (∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      (fun i => omult hopBack (runDrawing (h :: w)) (i, true)) =
        (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) +
          fun i => omult hopBack (runDrawing w) (i, true)) ∧
    (∀ p q : Drawing X, (∀ k : X × ℤ, markRecord k p = markRecord k q) → p = q) ∧
    (∀ (k : X × ℤ) (w w' : List (Fin d × Bool)),
      omult hopBack (runDrawing w) = omult hopBack (runDrawing w') →
        markRecord k (w.foldr (markHop tw ax) m₀) = markRecord k (w'.foldr (markHop tw ax) m₀)) ∧
    (∀ w : List (Fin d × Bool), w.foldr (markHop tw ax) m₀ = m₀ →
      (fun i => omult hopBack (runDrawing w) (i, true)) = 0) := by
  refine ⟨fun _ _ => rfl, ?_, fun h w => forward_count_cons h w, fun p q h => ?_, fun k w w' hom => ?_,
    fun w hw => ?_⟩
  · funext i; simp [omult, runDrawing]
  · funext x
    have := h (x, p x)
    simp only [markRecord, decide_true] at this
    exact (of_decide_eq_true this.symm).symm
  · have : w.foldr (markHop tw ax) m₀ = w'.foldr (markHop tw ax) m₀ := by
      funext x
      rw [a_runs_end_is_the_start_plus_its_count, a_runs_end_is_the_start_plus_its_count, hom]
    rw [this]
  · exact (APFSib.MobiusOccupant.TheRawFormIsAGrid.on_oriented_multiplicities_no_run_with_a_count_comes_back
      tw ax hinj hnt m₀ w).2 (by
        have : w.foldr (markHop tw ax) m₀ = w.foldr (fun (g : Fin d × Bool) (m : Drawing X) =>
            if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1))) m₀ := rfl
        rw [← this]; exact hw)

/-- **4.** So the places runs reach are the grid (row 877). -/
theorem the_places_kept_marks_reach_are_the_grid {X : Type*} [DecidableEq X] {d : ℕ}
    (tw : X → X) (ax : Fin d → X) (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j)
    (m₀ : Drawing X) :
    ∃ e : {p : Drawing X // ∃ w : List (Fin d × Bool), w.foldr (markHop tw ax) m₀ = p} ≃ (Fin d → ℤ),
      e ⟨m₀, [], rfl⟩ = 0 ∧
      (∀ (i : Fin d) (p q : {p : Drawing X // ∃ w : List (Fin d × Bool), w.foldr (markHop tw ax) m₀ = p}),
        q.1 = markHop tw ax (i, true) p.1 → e q = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p q : {p : Drawing X // ∃ w : List (Fin d × Bool), w.foldr (markHop tw ax) m₀ = p}),
        q.1 = markHop tw ax (i, false) p.1 → e q = e p - Pi.single i 1 := by
  obtain ⟨hrs, h0, hs, hB01, hOM, hnp⟩ :=
    the_world_of_kept_marks_meets_every_premise_of_the_grids_end tw ax hinj hnt m₀
  exact APFSib.GridWithoutRulingA.the_places_the_runs_reach_are_the_grid_without_ruling_A (markHop tw ax) m₀
    (fun w => w.foldr (markHop tw ax) m₀) (fun w i => omult hopBack (runDrawing w) (i, true)) rfl hrs h0 hs
    markRecord hB01 hOM hnp

open scoped Classical in
/-- **6.** With the occupant's quarter turns as the axis marks, the grid of three axes. -/
theorem with_the_occupants_quarter_turns_as_axis_marks_the_places_are_the_grid_of_three_axes
    (m₀ : Drawing Turn) :
    ∃ e : {p : Drawing Turn // ∃ w : List (Fin 3 × Bool), w.foldr (markHop twin axisMark) m₀ = p} ≃
      (Fin 3 → ℤ), e ⟨m₀, [], rfl⟩ = 0 := by
  obtain ⟨e, he0, -, -⟩ := the_places_kept_marks_reach_are_the_grid twin axisMark the_occupants_units_are_axis_marks_whose_twins_are_their_inverse_turns.1
    the_occupants_units_are_axis_marks_whose_twins_are_their_inverse_turns.2.1 m₀
  exact ⟨e, he0⟩
end APFOne.PlacesFromMarks
