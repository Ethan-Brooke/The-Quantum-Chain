/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_a_joint_field_held_at_finitely_many_pairs_of_places_moved_with_both_ways_reaches_the_grid_of_three_axes_the_first_ways_making_tells_the_places_apart
title: A joint field held at finitely many pairs of places, moved with both ways together, reaches the grid of three
 axes; the first way's making tells the places apart
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 21:51: "Grid" (the grid work left by packet 34: a joint held at more than one
 pair of places, and one way moved alone). Used: row 540 (APFOccupant.OnTheOriginal.the_grids_end_on_the_original_occupant,
 Obj); B01's class; Cont; the tied grid (APFPaper6.TiedGrid: step, resource, calibration, cap, InClass, gain,
 a_gain_is_in_the_class_iff); the joint field (APFPaper6.TwoWaysGrid: JField, zeroJ, openFirstAt; TwoWays.firstOpen);
 this packet's thirty-third and thirty-fourth files (movePlace, moving_back_undoes_moving, the_place_a_run_of_moves_reaches,
 the_counts_of_a_run_of_moves_step, moveStT, moving_the_tied_grid_keeps_one_profile_one). Basis line: built against
 master 76b2c9b, BASIS 58; bears on row 540 on the tied grid, record 108 and call 7 at the grid; no counted end
 imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words. The start: every record unmade, and any joint field.
 1. (a_run_of_moves_carries_the_joint_field) A run of moves, both ways together, leaves every record unmade, and
    what was held at a pair of places is held at the pair of places the run moves them to.
 2. (every_place_is_reached_by_a_run_of_moves) Every place is where a run of moves takes some place.
 3. (runs_of_moves_of_one_oriented_multiplicity_leave_one_state) So two runs of one oriented multiplicity leave one
    state.
 4. (a_finite_set_of_places_moved_into_itself_is_not_moved) A finite set of places, not empty, that a move along v
    keeps inside itself, has v nothing (its place furthest along v would go further).
 5. (a_run_back_to_the_start_object_has_counts_nothing_when_the_first_way_is_open_at_finitely_many_places) Record
    108's condition: if the first way can gain a side s at finitely many places, at least one, then a run of moves
    that leaves a state that is one B01 object with the start has counts nothing. The first way's making at each
    place tells the start's places apart from the moved ones.
 6. (a_field_held_at_finitely_many_pairs_is_open_to_the_first_way_at_finitely_many_places) A field held at finitely
    many pairs of places (nothing held elsewhere) has the first way open at finitely many places.
 7. (the_grids_end_on_the_tied_grid_for_a_joint_field_held_at_finitely_many_pairs_of_places_moved) So by row 540,
    for any joint field held at finitely many pairs of places, the first way open there on some side, every record
    unmade: the B01 objects runs of moves reach from it are the grid of three axes, each with the counts of any run
    that reaches it.
 8. (the_grids_end_for_a_joint_held_at_one_pair_of_places_the_ways_apart, the_grids_end_for_a_joint_held_at_two_pairs_of_places)
    Two cases: a joint held at one pair of places with the two ways at different places, where the pair's making,
    packet 34's witness, is open nowhere; and a field held at two pairs of places.
note: What it shows. Packet 34 held the joint at one pair of places with both ways at one place, and told places
 apart by the pair's making. Here any field held at finitely many pairs, the ways together or apart, and the first
 way's own making tells places apart. Not by this file: fields held at infinitely many pairs (a field the same at
 every place is moved into itself, and then runs do not reach the grid); a start with records made. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_moving_the_tied_grid_one_place_both_ways_together_keeps_one_profile_one_so_by_row_540_a_tied_joint_held_at_one_place_moved_reaches_the_grid_of_three_axes

set_option autoImplicit false

namespace APFSib.MobiusOccupant.MovedTiedGrid

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.MobiusOccupant.MovedGrid

/-- 1. A run of moves carries the joint field: every record stays unmade, and what was held at a pair of places is
held at the pair of places the run moves them to. -/
theorem a_run_of_moves_carries_the_joint_field (Ψ : JField) (w : List (Fin 3 × Bool)) :
    (w.foldr moveStT ((fun _ => false), Ψ)).1 = (fun _ => false) ∧
      ∀ p q, (w.foldr moveStT ((fun _ => false), Ψ)).2 (w.foldr movePlace p) (w.foldr movePlace q) = Ψ p q := by
  induction w with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons h w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, fun p q => ?_⟩
    · rw [List.foldr_cons]
      show (fun r => (w.foldr moveStT ((fun _ => false), Ψ)).1 (moveRcT (h.1, !h.2) r)) = _
      rw [ih1]
    · rw [List.foldr_cons, List.foldr_cons, List.foldr_cons]
      show (w.foldr moveStT ((fun _ => false), Ψ)).2 (movePlace (h.1, !h.2) (movePlace h (w.foldr movePlace p)))
        (movePlace (h.1, !h.2) (movePlace h (w.foldr movePlace q))) = Ψ p q
      rw [(moving_back_undoes_moving h _).1, (moving_back_undoes_moving h _).1, ih2]

/-- 2. Every place is where a run of moves takes some place. -/
theorem every_place_is_reached_by_a_run_of_moves (w : List (Fin 3 × Bool)) (r : V3) :
    w.foldr movePlace ⟨r.x - APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (0, true),
      r.y - APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (1, true),
      r.z - APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (2, true)⟩ = r := by
  rw [the_place_a_run_of_moves_reaches]
  ext <;> simp

/-- 3. Two runs of moves of one oriented multiplicity leave one state. -/
theorem runs_of_moves_of_one_oriented_multiplicity_leave_one_state (Ψ : JField) (w w' : List (Fin 3 × Bool))
    (e : APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) =
      APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w')) :
    w.foldr moveStT ((fun _ => false), Ψ) = w'.foldr moveStT ((fun _ => false), Ψ) := by
  have hsame : ∀ p, w.foldr movePlace p = w'.foldr movePlace p := by
    intro p
    rw [the_place_a_run_of_moves_reaches, the_place_a_run_of_moves_reaches, e]
  obtain ⟨a1, a2⟩ := a_run_of_moves_carries_the_joint_field Ψ w
  obtain ⟨b1, b2⟩ := a_run_of_moves_carries_the_joint_field Ψ w'
  refine Prod.ext (a1.trans b1.symm) (funext fun r => funext fun t => ?_)
  rw [← every_place_is_reached_by_a_run_of_moves w r, ← every_place_is_reached_by_a_run_of_moves w t, a2,
    hsame, hsame, b2]

/-- 4. A finite set of places, not empty, that a move along `v` keeps inside itself, has `v` nothing. -/
theorem a_finite_set_of_places_moved_into_itself_is_not_moved (S : Set V3) (hS : S.Finite) (hne : S.Nonempty)
    (v : Fin 3 → ℤ) (hv : ∀ p ∈ S, (⟨p.x + v 0, p.y + v 1, p.z + v 2⟩ : V3) ∈ S) : v = 0 := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image hS.toFinset
    (fun p : V3 => v 0 * p.x + v 1 * p.y + v 2 * p.z) ((Set.Finite.toFinset_nonempty hS).2 hne)
  have hq := hmax _ ((Set.Finite.mem_toFinset hS).2 (hv p ((Set.Finite.mem_toFinset hS).1 hp)))
  simp only at hq
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 0 := by nlinarith
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  funext k
  fin_cases k
  exacts [h0, h1, h2]

/-- 5. **Record 108's condition, for a field the first way can gain a side of at finitely many places.** -/
theorem a_run_back_to_the_start_object_has_counts_nothing_when_the_first_way_is_open_at_finitely_many_places
    (C : NNReal) (hC : 1 ≤ C) (g : APFPaper6.TiedGrid.Ctx) (Ψ : JField) (s : Bool)
    (hfin : {p : V3 | openFirstAt p s Ψ}.Finite) (hne : ∃ p, openFirstAt p s Ψ) (w : List (Fin 3 × Bool))
    (e : APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) (w.foldr moveStT ((fun _ => false), Ψ)) =
      APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g) ((fun _ => false), Ψ)) :
    (fun k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (k, true)) = 0 := by
  have hr := (Equivalence.eqvGen_iff
    (r := fun a b : APFPaper6.TiedGrid.St =>
      Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g a =
      Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g b)
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩).1 (Quot.eqvGen_exact e)
  have hiff : ∀ p, openFirstAt p s (w.foldr moveStT ((fun _ => false), Ψ)).2 → openFirstAt p s Ψ := by
    intro p hp
    have hw := congrFun hr (APFPaper6.TiedGrid.gain g true p s)
    have yes : APFPaper6.TiedGrid.InClass C g (w.foldr moveStT ((fun _ => false), Ψ))
        (APFPaper6.TiedGrid.gain g true p s) := by
      rw [APFPaper6.TiedGrid.a_gain_is_in_the_class_iff]
      exact ⟨hp, hC⟩
    have yes' : APFPaper6.TiedGrid.InClass C g ((fun _ => false), Ψ) (APFPaper6.TiedGrid.gain g true p s) := by
      show Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
        (APFPaper6.TiedGrid.cap C) g _ _
      rw [← hw]
      exact yes
    rw [APFPaper6.TiedGrid.a_gain_is_in_the_class_iff] at yes'
    exact yes'.1
  apply a_finite_set_of_places_moved_into_itself_is_not_moved {p : V3 | openFirstAt p s Ψ} hfin hne
  intro p hp
  obtain ⟨q, hq⟩ := hp
  have hmoved : openFirstAt (w.foldr movePlace p) s (w.foldr moveStT ((fun _ => false), Ψ)).2 := by
    refine ⟨w.foldr movePlace q, ?_⟩
    rw [(a_run_of_moves_carries_the_joint_field Ψ w).2]
    exact hq
  have := hiff _ hmoved
  rw [the_place_a_run_of_moves_reaches] at this
  exact this

/-- 6. A field held at finitely many pairs of places has the first way open at finitely many places. -/
theorem a_field_held_at_finitely_many_pairs_is_open_to_the_first_way_at_finitely_many_places (Ψ : JField)
    (S : Finset (V3 × V3)) (hS : ∀ p q, (p, q) ∉ S → Ψ p q = zeroJ) (s : Bool) :
    {p : V3 | openFirstAt p s Ψ}.Finite := by
  apply (S.image Prod.fst).finite_toSet.subset
  rintro p ⟨q, hq⟩
  rw [Finset.coe_image, Set.mem_image]
  by_contra hno
  have hpq : (p, q) ∉ S := fun hin => hno ⟨(p, q), hin, rfl⟩
  rw [hS p q hpq] at hq
  cases s <;> exact hq rfl

/-- 7. **The grid's end on the tied grid for a joint field held at finitely many pairs of places.** By row 540,
the B01 objects of the tied grid that runs of moves, both ways together, reach from a field held at finitely many
pairs of places, the first way open there on some side, every record unmade, are the grid of three axes, each with
the counts of any run that reaches it. -/
theorem the_grids_end_on_the_tied_grid_for_a_joint_field_held_at_finitely_many_pairs_of_places_moved (C : NNReal)
    (hC : 1 ≤ C) (g : APFPaper6.TiedGrid.Ctx) (Ψ : JField) (S : Finset (V3 × V3))
    (hS : ∀ p q, (p, q) ∉ S → Ψ p q = zeroJ) (s : Bool) (hopen : ∃ p q, APFPaper6.TwoWays.firstOpen s (Ψ p q)) :
    ∃ e : {p : APFOccupant.OnTheOriginal.Obj APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource
          APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g //
        ∃ w, APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource
          APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g)
          (w.foldr moveStT ((fun _ => false), Ψ)) = p} ≃ (Fin 3 → ℤ),
      ∀ w, e ⟨APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource
          APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g)
          (w.foldr moveStT ((fun _ => false), Ψ)), w, rfl⟩ =
        fun k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (k, true) := by
  apply APFOccupant.OnTheOriginal.the_grids_end_on_the_original_occupant APFPaper6.TiedGrid.step
    APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g moveStT
    ((fun _ => false), Ψ) (fun h x y e => moving_the_tied_grid_keeps_one_profile_one _ h g x y e)
    (fun w k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (k, true))
  · funext k; simp [APFOriented.omult, APFOriented.runDrawing]
  · exact the_counts_of_a_run_of_moves_step
  · intro w w' e v _
    rw [runs_of_moves_of_one_oriented_multiplicity_leave_one_state Ψ w w' e]
  · obtain ⟨p, q, hpq⟩ := hopen
    exact a_run_back_to_the_start_object_has_counts_nothing_when_the_first_way_is_open_at_finitely_many_places
      C hC g Ψ s (a_field_held_at_finitely_many_pairs_is_open_to_the_first_way_at_finitely_many_places Ψ S hS s)
      ⟨p, q, hpq⟩

/-- 8. A joint held at one pair of places with the two ways at different places: the pair's making is open nowhere
there, yet the grid's end holds. -/
theorem the_grids_end_for_a_joint_held_at_one_pair_of_places_the_ways_apart (C : NNReal) (hC : 1 ≤ C)
    (g : APFPaper6.TiedGrid.Ctx) (c d : V3) (hcd : c ≠ d) (J : APFPaper6.TwoWays.Joint2) (s : Bool)
    (hJ : APFPaper6.TwoWays.firstOpen s J) :
    (∀ p u, ¬ openPairAt p u (onlyAtJ c d J)) ∧
    ∃ e : {p : APFOccupant.OnTheOriginal.Obj APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource
          APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g //
        ∃ w, APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource
          APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g)
          (w.foldr moveStT ((fun _ => false), onlyAtJ c d J)) = p} ≃ (Fin 3 → ℤ),
      ∀ w, e ⟨APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource
          APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g)
          (w.foldr moveStT ((fun _ => false), onlyAtJ c d J)), w, rfl⟩ =
        fun k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (k, true) := by
  refine ⟨fun p u ho => ?_, ?_⟩
  · have hnot : ¬ (p = c ∧ p = d) := fun h => hcd (h.1.symm.trans h.2)
    change pairOpen u (onlyAtJ c d J p p) at ho
    simp only [onlyAtJ, if_neg hnot] at ho
    apply ho
    cases u <;> rfl
  · apply the_grids_end_on_the_tied_grid_for_a_joint_field_held_at_finitely_many_pairs_of_places_moved C hC g
      (onlyAtJ c d J) {(c, d)} _ s ⟨c, d, by simpa [onlyAtJ] using hJ⟩
    intro p q hpq
    have hne : ¬ (p = c ∧ q = d) := fun h => hpq (by simp [h.1, h.2])
    simp only [onlyAtJ, if_neg hne]

/-- 8. A field held at two pairs of places. -/
theorem the_grids_end_for_a_joint_held_at_two_pairs_of_places (C : NNReal) (hC : 1 ≤ C)
    (g : APFPaper6.TiedGrid.Ctx) (c d c' d' : V3) (J J' : APFPaper6.TwoWays.Joint2) (s : Bool)
    (hJ : APFPaper6.TwoWays.firstOpen s J) :
    ∃ e : {p : APFOccupant.OnTheOriginal.Obj APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource
          APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g //
        ∃ w, APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource
          APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g)
          (w.foldr moveStT ((fun _ => false),
            fun p q => if p = c ∧ q = d then J else if p = c' ∧ q = d' then J' else zeroJ)) = p} ≃ (Fin 3 → ℤ),
      ∀ w, e ⟨APFB01.physicalClass (Cont APFPaper6.TiedGrid.step APFPaper6.TiedGrid.resource
          APFPaper6.TiedGrid.calibration (APFPaper6.TiedGrid.cap C) g)
          (w.foldr moveStT ((fun _ => false),
            fun p q => if p = c ∧ q = d then J else if p = c' ∧ q = d' then J' else zeroJ)), w, rfl⟩ =
        fun k => APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (k, true) := by
  apply the_grids_end_on_the_tied_grid_for_a_joint_field_held_at_finitely_many_pairs_of_places_moved C hC g _
    {(c, d), (c', d')} _ s ⟨c, d, by simpa using hJ⟩
  intro p q hpq
  have h1 : ¬ (p = c ∧ q = d) := fun h => hpq (by simp [h.1, h.2])
  have h2 : ¬ (p = c' ∧ q = d') := fun h => hpq (by simp [h.1, h.2])
  simp only [if_neg h1, if_neg h2]

end APFSib.MobiusOccupant.MovedTiedGrid
