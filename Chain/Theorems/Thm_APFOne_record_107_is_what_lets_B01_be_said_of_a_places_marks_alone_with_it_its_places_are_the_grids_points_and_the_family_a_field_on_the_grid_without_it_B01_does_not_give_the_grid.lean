/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 727; research, record 196)
name: APFOne_record_107_is_what_lets_B01_be_said_of_a_places_marks_alone_with_it_its_places_are_the_grids_points_and_the_family_a_field_on_the_grid_without_it_B01_does_not_give_the_grid
title: Record 107 is what lets B01 be said of a place's marks alone. With it, record 107's places are the grid's
 points and the family a field on the grid; without it, B01 does not give the grid
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 11:34 Pacific: "yes", to this seat's offer of 11:29 to start on
 record 107 (tie a place read by what it keeps to record 107's family of contexts at a point). Record 107
 (4 December): a place is the family of contexts at a point, the bridge between the marks and the grid; until the
 grid is derived, a point is a place's position as its relations to its neighbours give it. Built on row 1583 (Sib,
 the world does not wrap) and row 1574.
status: PROVED (standard axioms).
statement: in words. A place keeps marks (R1 and R3, record 210) and holds a family (record 107). Its records are
 the marks it keeps and the records of its family. B01, said of all of them: places that agree on every record are
 one.
 1. Under B01, a place's marks alone tell it apart just when places at one point, telling the same marks, hold one
    family.
 2. With B01 and that, the reading of record 107 here, the world does not wrap, the places the runs reach are the
    grid of three axes with each hop a unit step, and the family a place holds is a field on the grid read at its
    point.
 3. Without it, B01 does not give the grid. On one axis, let a step forward change the family's kind and a step back
    not. Every place keeps the marks of its point, and B01 holds. Yet a step forward and a step back from the start
    reach a place that keeps the start's marks and is not the start.
note: What it shows. Row 1583's premise hB01, B01 said of a place's marks alone, is B01 said of all its records
 together with record 107, read as: places at one point hold one family. So record 107 is the bridge the end
 needs: with it, its places are the grid's points and what they hold is a field on the grid; without it, B01 alone
 does not give the grid (3). The reading made here: record 107's "point" is what a place's kept marks tell. Record
 107 itself says that, until the grid is derived, a point is a place's position as its relations to its neighbours
 give it; on rows 1576 and 1583 those relations are the hops, and what they give is the oriented count of the marks
 kept. Not shown: what a family is made of beyond its records, or record 105's continuum in it. Research row: not an
 installed count change (record 196). No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_world_does_not_wrap_a_place_keeps_one_drawing_of_marks_so_a_run_back_to_the_start_has_count_nought_and_the_grids_end_holds_without_record_108s_premise

set_option autoImplicit false

open APFOriented APFOne.PlacesFromMarks APFSib.TheWorldDoesNotWrap

namespace APFOne.PlacesAreFamiliesAtPoints

/-- 1. With B01 said of all a place's records, the marks it keeps and the records of the family it holds, its marks
alone tell it apart just when places at one point hold one family. -/
theorem under_B01_a_places_marks_alone_tell_it_apart_just_when_places_at_one_point_hold_one_family
    {P X F R V : Type*} (keep : P → Drawing X) (fam : P → F) (frec : R → F → V)
    (hB01 : ∀ p q : P, (∀ k : X × ℤ, markRecord k (keep p) = markRecord k (keep q)) →
      (∀ r, frec r (fam p) = frec r (fam q)) → p = q) :
    (∀ p q : P, (∀ k : X × ℤ, markRecord k (keep p) = markRecord k (keep q)) → p = q) ↔
      (∀ p q : P, (∀ k : X × ℤ, markRecord k (keep p) = markRecord k (keep q)) → fam p = fam q) := by
  constructor
  · intro h p q hk
    rw [h p q hk]
  · intro h p q hk
    exact hB01 p q hk (fun r => by rw [h p q hk])

open scoped Classical in
/-- 2. **Record 107's places are the grid's points.** With B01 said of all a place's records, and one family held
at each point (record 107: a place is the family of contexts at a point), the places the runs reach are the grid of
three axes, each hop a unit step, and the family a place holds is a field on the grid read at its point. -/
theorem record_107s_places_are_the_points_of_the_grid_of_three_axes_and_the_family_is_a_field_on_it
    {P F R V : Type*} (hop : Fin 3 × Bool → P → P) (o : P) (reach : List (Fin 3 × Bool) → P)
    (cnt : List (Fin 3 × Bool) → Fin 3 → ℤ) (hr0 : reach [] = o)
    (hrs : ∀ (h : Fin 3 × Bool) (w : List (Fin 3 × Bool)), reach (h :: w) = hop h (reach w))
    (h0 : cnt [] = 0)
    (hs : ∀ (h : Fin 3 × Bool) (w : List (Fin 3 × Bool)),
      cnt (h :: w) = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (keep : P → Drawing Turn)
    (hkeep : ∀ (g : Fin 3 × Bool) (p : P), keep (hop g p) = markHop twin axisMark g (keep p))
    (fam : P → F) (frec : R → F → V)
    (hB01 : ∀ p q : P, (∀ k : Turn × ℤ, markRecord k (keep p) = markRecord k (keep q)) →
      (∀ r, frec r (fam p) = frec r (fam q)) → p = q)
    (h107 : ∀ p q : P, (∀ k : Turn × ℤ, markRecord k (keep p) = markRecord k (keep q)) → fam p = fam q) :
    (∀ w, reach w = o → cnt w = 0) ∧
      ∃ e : {p : P // ∃ w, reach w = p} ≃ (Fin 3 → ℤ), e ⟨o, [], hr0⟩ = 0 ∧
        (∀ (i : Fin 3) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, true) p.1 →
          e q = e p + Pi.single i 1) ∧
        (∀ (i : Fin 3) (p q : {p : P // ∃ w, reach w = p}), q.1 = hop (i, false) p.1 →
          e q = e p - Pi.single i 1) ∧
        ∃ φ : (Fin 3 → ℤ) → F, ∀ p : {p : P // ∃ w, reach w = p}, fam p.1 = φ (e p) := by
  have hu := the_occupants_units_are_axis_marks_whose_twins_are_their_inverse_turns
  have hB := (under_B01_a_places_marks_alone_tell_it_apart_just_when_places_at_one_point_hold_one_family
    keep fam frec hB01).2 h107
  refine ⟨the_world_does_not_wrap twin axisMark hu.1 hu.2.1 hop o reach cnt hr0 hrs h0 hs keep hkeep, ?_⟩
  obtain ⟨e, he0, hf, hb⟩ := the_places_the_runs_reach_are_the_grid_with_places_read_by_what_they_keep twin
    axisMark hu.1 hu.2.1 hop o reach cnt hr0 hrs h0 hs keep hkeep hB
  refine ⟨e, he0, hf, hb, fun v => fam (e.symm v).1, fun p => ?_⟩
  simp

/-- 3. **Without record 107, B01 alone does not give the grid.** On one axis: a world whose places are a point
and a family of two kinds, where a step forward changes the kind and a step back does not. Every place keeps the
marks of its point. B01 said of all its records holds, the marks and the family. Yet a step forward and a step back
from the start reach a place at the start's point, keeping the start's marks, that is not the start. -/
theorem without_record_107_B01_alone_does_not_give_one_place_at_each_point :
    let hop : Fin 1 × Bool → Bool × ℤ → Bool × ℤ := fun g p => if g.2 then (!p.1, p.2 + 1) else (p.1, p.2 - 1)
    let keep : Bool × ℤ → Drawing Bool := fun p x => p.2 * omult not (once true) x
    let fam : Bool × ℤ → Bool := fun p => p.1
    (∀ (g : Fin 1 × Bool) (p : Bool × ℤ), keep (hop g p) = markHop not ![true] g (keep p)) ∧
      (∀ p q : Bool × ℤ, (∀ k : Bool × ℤ, markRecord k (keep p) = markRecord k (keep q)) →
        fam p = fam q → p = q) ∧
      hop (0, false) (hop (0, true) (false, 0)) = (true, 0) ∧
      (∀ k : Bool × ℤ, markRecord k (keep (true, 0)) = markRecord k (keep (false, 0))) ∧
      ((true, 0) : Bool × ℤ) ≠ (false, 0) := by
  intro hop keep fam
  refine ⟨fun g p => ?_, fun p q hk hf => ?_, by simp [hop], fun k => by simp [keep], by simp⟩
  · rcases g with ⟨g1, g2⟩
    funext x
    cases g2 <;> simp [hop, keep, markHop] <;> ring
  · have h1 := hk (true, p.2)
    simp [markRecord, keep, omult, once] at h1
    have hq : q.2 = p.2 := by omega
    exact Prod.ext hf hq.symm

end APFOne.PlacesAreFamiliesAtPoints
