/-
APF Foundation Ledger — theorem node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_the_world_does_not_wrap_a_place_keeps_one_drawing_of_marks_so_a_run_back_to_the_start_has_count_nought_and_the_grids_end_holds_without_record_108s_premise
title: The world does not wrap: a place keeps one drawing of marks, so a run back to the start has count nought, and
 the grid's end holds without record 108's premise
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-13.1, sha256 c7bf7eea…37d8.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14, Pacific: 10:43, "it doesnt wrap. can we derive this?"; 10:45, "I rule yes
 for both - no need for a tee up", ruling yes on R1 and R3 of row 1574 (R1: a place's records are the marks it
 keeps, record 124 read both ways; R3: a record reads each mark's oriented multiplicity). With record 208 (10:33: a
 making's record is its axis and side alone, its place read from the oriented count of the marks kept). Built on
 row 1574 (APFOne.PlacesFromMarks) and row 877 (the grid's end without ruling A).
status: PROVED (standard axioms).
statement: in words. Places P, a hop map, a start o, reach and count as at row 877. What a place keeps is a drawing
 of marks (keep : P → Drawing X), read by oriented multiplicity (R1 and R3). A hop draws its axis's mark, forward,
 or its twin, back (hkeep: record 208 with the basement's sentence said of records). The axis marks are different,
 and none is another's twin.
 1. What a run's end keeps is the run's marks drawn onto what the start keeps.
 2. Row 877's count is the run's oriented count.
 3. (The world does not wrap.) A run that comes back to its start has count nought: record 108's condition, by
    theorem. B01 is not used: a place keeps one drawing, so coming back is keeping what the start keeps, and the
    marks a run draws cancel only when its count is nought.
 4. (The grid's end without record 108's premise.) With B01 said of these records, the places the runs reach are the
    grid of d axes, the start at nought, each hop a unit step. Row 877's premises hOM and hnp are not assumed: both
    are theorems here.
 5. With the occupant's quarter turns as the axis marks (row 1574, statement 5): the world does not wrap, and the
    places the runs reach are the grid of three axes.
note: What it shows. Record 108 left open whether the world closes on itself. Read with R1 and R3 and record 208,
 a place is what it keeps, and what it keeps is the oriented count of the marks its runs drew; a world that wrapped
 would have one place keep two different drawings. So it does not wrap, and the premise leaves the grid's end. What
 it does not show: that these places are record 107's places (the family of contexts at a point); nothing here
 ties the two. The grid is unbounded here; with capacity as billed in row 1578 it is a bounded piece of it, still
 unwrapped. Research packet, Closet; not a count change until the builder reads it so. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_places_read_as_the_oriented_count_of_kept_marks_meet_every_premise_of_the_grids_end_record_108s_condition_by_theorem_and_the_occupants_quarter_turns_are_the_axis_marks

set_option autoImplicit false

open APFOriented APFSib.MobiusOccupant.GridRuns APFOne.PlacesFromMarks

namespace APFSib.TheWorldDoesNotWrap

/-- **1.** What a run's end keeps is the run's marks drawn onto what the start keeps. -/
theorem what_a_runs_end_keeps {P X : Type*} [DecidableEq X] {d : ℕ} (tw : X → X) (ax : Fin d → X)
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (keep : P → Drawing X) (hkeep : ∀ (g : Fin d × Bool) (p : P), keep (hop g p) = markHop tw ax g (keep p))
    (w : List (Fin d × Bool)) :
    keep (reach w) = w.foldr (markHop tw ax) (keep o) := by
  induction w with
  | nil => rw [hr0]; rfl
  | cons g w ih => rw [hrs, hkeep, ih]; rfl

/-- **2.** Row 877's count is the run's oriented count. -/
theorem the_count_is_the_runs_oriented_count {d : ℕ} (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (w : List (Fin d × Bool)) : cnt w = fun i => omult hopBack (runDrawing w) (i, true) := by
  induction w with
  | nil => rw [h0]; funext i; simp [omult, runDrawing]
  | cons g w ih => rw [hs, ih, forward_count_cons]

/-- **3. The world does not wrap:** a run that comes back to its start has count nought (record 108's condition),
by theorem. B01 is not used. -/
theorem the_world_does_not_wrap {P X : Type*} [DecidableEq X] {d : ℕ} (tw : X → X) (ax : Fin d → X)
    (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j)
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (keep : P → Drawing X) (hkeep : ∀ (g : Fin d × Bool) (p : P), keep (hop g p) = markHop tw ax g (keep p))
    (w : List (Fin d × Bool)) (hw : reach w = o) : cnt w = 0 := by
  rw [the_count_is_the_runs_oriented_count cnt h0 hs w]
  have hk : w.foldr (markHop tw ax) (keep o) = keep o := by
    rw [← what_a_runs_end_keeps tw ax hop o reach hr0 hrs keep hkeep w, hw]
  exact (APFSib.MobiusOccupant.TheRawFormIsAGrid.on_oriented_multiplicities_no_run_with_a_count_comes_back
    tw ax hinj hnt (keep o) w).2 (by
      have : w.foldr (markHop tw ax) (keep o) = w.foldr (fun (g : Fin d × Bool) (m : Drawing X) =>
          if g.2 then m + omult tw (once (ax g.1)) else m - omult tw (once (ax g.1))) (keep o) := rfl
      rw [← this]; exact hk)

/-- **4. The grid's end without record 108's premise:** with B01 said of a place's records, the oriented counts of
the marks it keeps, the places the runs reach are the grid of `d` axes. Row 877's `hOM` and `hnp` are theorems. -/
theorem the_places_the_runs_reach_are_the_grid_with_places_read_by_what_they_keep
    {P X : Type*} [DecidableEq X] {d : ℕ} (tw : X → X) (ax : Fin d → X)
    (hinj : Function.Injective ax) (hnt : ∀ i j, tw (ax i) ≠ ax j)
    (hop : Fin d × Bool → P → P) (o : P) (reach : List (Fin d × Bool) → P)
    (cnt : List (Fin d × Bool) → Fin d → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin d × Bool) (w : List (Fin d × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (keep : P → Drawing X) (hkeep : ∀ (g : Fin d × Bool) (p : P), keep (hop g p) = markHop tw ax g (keep p))
    (hB01 : ∀ p q : P, (∀ k : X × ℤ, markRecord k (keep p) = markRecord k (keep q)) → p = q) :
    ∃ e : {p : P // ∃ w, reach w = p} ≃ (Fin d → ℤ), e ⟨o, [], hr0⟩ = 0 ∧
      (∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, true) p.1 → e q = e p + Pi.single i 1) ∧
      ∀ (i : Fin d) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, false) p.1 → e q = e p - Pi.single i 1 :=
  APFSib.GridWithoutRulingA.the_places_the_runs_reach_are_the_grid_without_ruling_A hop o reach cnt hr0 hrs h0 hs
    (fun k p => markRecord k (keep p)) hB01
    (fun k w w' hom => by
      show markRecord k (keep (reach w)) = markRecord k (keep (reach w'))
      rw [what_a_runs_end_keeps tw ax hop o reach hr0 hrs keep hkeep w,
        what_a_runs_end_keeps tw ax hop o reach hr0 hrs keep hkeep w']
      congr 1
      funext x
      rw [a_runs_end_is_the_start_plus_its_count, a_runs_end_is_the_start_plus_its_count, hom])
    (the_world_does_not_wrap tw ax hinj hnt hop o reach cnt hr0 hrs h0 hs keep hkeep)

open scoped Classical in
/-- **5.** With the occupant's quarter turns as the axis marks: the world does not wrap, and the places the runs
reach are the grid of three axes. -/
theorem with_the_occupants_quarter_turns_the_world_does_not_wrap_and_is_the_grid_of_three_axes {P : Type*}
    (hop : Fin 3 × Bool → P → P) (o : P) (reach : List (Fin 3 × Bool) → P)
    (cnt : List (Fin 3 × Bool) → Fin 3 → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin 3 × Bool) (w : List (Fin 3 × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin 3 × Bool) (w : List (Fin 3 × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (keep : P → Drawing Turn)
    (hkeep : ∀ (g : Fin 3 × Bool) (p : P), keep (hop g p) = markHop twin axisMark g (keep p))
    (hB01 : ∀ p q : P, (∀ k : Turn × ℤ, markRecord k (keep p) = markRecord k (keep q)) → p = q) :
    (∀ w, reach w = o → cnt w = 0) ∧
      ∃ e : {p : P // ∃ w, reach w = p} ≃ (Fin 3 → ℤ), e ⟨o, [], hr0⟩ = 0 := by
  have hu := the_occupants_units_are_axis_marks_whose_twins_are_their_inverse_turns
  refine ⟨the_world_does_not_wrap twin axisMark hu.1 hu.2.1 hop o reach cnt hr0 hrs h0 hs keep hkeep, ?_⟩
  obtain ⟨e, he0, -, -⟩ := the_places_the_runs_reach_are_the_grid_with_places_read_by_what_they_keep twin axisMark
    hu.1 hu.2.1 hop o reach cnt hr0 hrs h0 hs keep hkeep hB01
  exact ⟨e, he0⟩

end APFSib.TheWorldDoesNotWrap
