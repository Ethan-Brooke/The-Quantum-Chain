/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper6_one_world_is_not_given_by_places_joined_to_their_neighbours_two_grids_apart_meet_every_other_premise_it_follows_where_runs_read_nothing_unreached_ways_go_back_and_hops_move
title: One world is not given by places joined to their neighbours: two grids apart meet every other premise.
 It follows where records of runs read nothing at a place no run reaches, ways go back, and hops move
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 21:56 Pacific: "Proceed", to this seat's next
 step of 21:53: leads L4 and L5 of the plan of 18:06. Lead L4: does call 5 of record 109 (every place is
 reached from one by a run of hops, the premise hconn of row 371) follow from record 107 (a place is the family
 of contexts at a point, joined to its neighbours by ways) with 18 November 15:39 (a family is contexts joined
 by ways)? A direction; not a ruling. Imported: row 371 (pass 372), whose premises are used as typed there.
 Rulings behind those premises, by the records on file: B01 at revision 2026-11-28.1 as call 7 reads it; 21
 November 10:31 HST, A; record 109's calls 4 and 5. Ruling B of 21 November 10:31 HST (in one record a way
 reaches only a neighbouring place), read to the letter in that record's own words as also saying a way does
 not stay where it is: that reading was NOT RULED as a reading.
status: PROVED, for any number of axes. Statements 1, 3 and 4 are controls on SUPPLIED worlds built in their
 proofs. Statement 2 is from named hypotheses: (hB01) and (hA) as in row 371; (hkindAll) row 371's (hkind),
 with one clause more: a record of runs reads the same at every place that no run reaches; (hback) a hop and
 the hop to the other side of its axis come back, at every place; (hmove) no hop leaves a place where it is.
 Statement 5 is row 371's statement 5 with (hconn) replaced by those three. Nothing is derived from the six
 inputs alone.
statement: in words.
 1. Control. Two copies of the grid, side by side, with no hop from one to the other: they meet every premise
    of row 371 but one world, every hop has its way back at every place, and no hop leaves a place where it
    is. Yet a place of the second copy is reached by no run. So one world does not follow from places joined
    to their neighbours by ways, with the other premises of row 371.
 2. Where a record of runs reads nothing at a place no run reaches, a hop and its way back come back at every
    place, and no hop leaves a place where it is, every place is reached by a run of hops.
 3. Control. Without (hmove): the grid with one place more that every hop leaves where it is meets the rest of
    statement 2's premises, and that place is reached by no run.
 4. Control. Without (hback): the grid with one place more whose every hop leads to the start meets the rest
    of statement 2's premises, and that place is reached by no run.
 5. So, with (hkindAll), (hback) and (hmove) in place of (hconn), the places are the whole points less the
    periods: row 371's statement 5.
note: What it shows. Call 5 says the world is one world. That is a fact about the whole, as record 108's
 question of closing is: places each joined to their neighbours, by ways that go both ways, do not fix it
 (statement 1). What does fix it (statement 2) is three sentences: the "nothing more" of call 4 said also of
 places no run reaches, ways that go back, and hops that move. Statements 3 and 4 show the last two are each
 needed. So call 5 can leave the chain only if those three are ruled; that is not fewer premises, unless they
 are already ruled or follow. Whether they are is put in the builder's note on pass 379. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper6_by_B01_with_ruling_A_and_a_run_of_hops_read_only_through_its_oriented_count_runs_of_one_count_reach_one_place_so_the_places_are_the_grid_up_to_its_periods

set_option autoImplicit false

namespace APFPaper6.OneWorld

open APFPaper6.GridFromRecords

/-- **1. Control: two grids apart meet every premise of row 371 but one world.** -/
theorem control_two_grids_apart_meet_every_other_premise_with_ways_back_and_hops_that_move_and_one_world_fails
    (d : ℕ) :
    ∃ (hop : Fin d × Bool → Bool × (Fin d → ℤ) → Bool × (Fin d → ℤ))
      (reach : List (Fin d × Bool) → Bool × (Fin d → ℤ)) (cnt : List (Fin d × Bool) → Fin d → ℤ)
      (ρ : Bool × (Fin d → ℤ) → Bool × (Fin d → ℤ) → Bool) (ctx : Bool × (Fin d → ℤ) → Unit),
      reach [] = (false, 0) ∧ (∀ h w, reach (h :: w) = hop h (reach w)) ∧ cnt [] = 0 ∧
      (∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) ∧
      (∀ p q, (∀ k, ρ k p = ρ k q) → p = q) ∧ (∀ p q, ctx p = ctx q) ∧
      (∀ k, (∃ l : Unit → Bool, ∀ p, ρ k p = l (ctx p)) ∨
        (∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w))) ∧
      (∀ i p, hop (i, false) (hop (i, true) p) = p ∧ hop (i, true) (hop (i, false) p) = p) ∧
      (∀ h p, hop h p ≠ p) ∧
      ¬ ∀ p, ∃ w, reach w = p := by
  refine ⟨fun h p => (p.1, (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + p.2),
    fun w => (false, (w.map fun h => if h.2 then Pi.single h.1 (1 : ℤ) else -Pi.single h.1 1).sum),
    fun w => (w.map fun h => if h.2 then Pi.single h.1 (1 : ℤ) else -Pi.single h.1 1).sum,
    fun k p => decide (k = p), fun _ => (), rfl, fun h w => by simp, by simp, fun h w => by simp,
    fun p q h => ?_, fun _ _ => rfl, fun k => Or.inr ⟨fun v => decide (k = (false, v)), fun w => rfl⟩,
    fun i p => ?_, fun h p e => ?_, fun hc => ?_⟩
  · simpa using h p
  · constructor <;> ext <;> simp
  · have e1 := congrFun (congrArg Prod.snd e) h.1
    obtain ⟨i, s⟩ := h
    cases s <;> simp at e1
  · obtain ⟨w, hw⟩ := hc (true, 0)
    simp at hw

/-- **2. Where records of runs read nothing at a place no run reaches, ways go back and hops move, every
place is reached by a run of hops.** -/
theorem where_runs_read_nothing_unreached_ways_go_back_and_hops_move_every_place_is_reached
    {P C ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P)
    (reach : List (Fin d × Bool) → P) (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (hrc : ∀ h w, reach (h :: w) = hop h (reach w))
    (ρ : ι → P → Bool) (ctx : P → C)
    (hB01 : ∀ p q, (∀ k, ρ k p = ρ k q) → p = q) (hA : ∀ p q, ctx p = ctx q)
    (hkindAll : ∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨
      ((∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)) ∧
        ∃ c : Bool, ∀ p, (∀ w, reach w ≠ p) → ρ k p = c))
    (hback : ∀ i p, hop (i, false) (hop (i, true) p) = p)
    (hmove : ∀ h p, hop h p ≠ p) (i0 : Fin d) :
    ∀ p, ∃ w, reach w = p := by
  by_contra hne
  simp only [not_forall, not_exists] at hne
  obtain ⟨p, hp⟩ := hne
  have hq : ∀ w, reach w ≠ hop (i0, true) p := by
    intro w hw
    apply hp ((i0, false) :: w)
    rw [hrc, hw, hback]
  apply hmove (i0, true) p
  apply hB01
  intro k
  rcases hkindAll k with ⟨l, hl⟩ | ⟨_, c, hc⟩
  · rw [hl, hl, hA]
  · rw [hc _ hq, hc _ hp]

/-- **3. Control: without hops that move, one world fails.** -/
theorem control_a_place_more_that_every_hop_leaves_where_it_is_meets_the_rest_and_is_reached_by_no_run
    (d : ℕ) (i0 : Fin d) :
    ∃ (hop : Fin d × Bool → Option (Fin d → ℤ) → Option (Fin d → ℤ))
      (reach : List (Fin d × Bool) → Option (Fin d → ℤ)) (cnt : List (Fin d × Bool) → Fin d → ℤ)
      (ρ : Option (Fin d → ℤ) → Option (Fin d → ℤ) → Bool) (ctx : Option (Fin d → ℤ) → Unit),
      reach [] = some 0 ∧ (∀ h w, reach (h :: w) = hop h (reach w)) ∧ cnt [] = 0 ∧
      (∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) ∧
      (∀ p q, (∀ k, ρ k p = ρ k q) → p = q) ∧ (∀ p q, ctx p = ctx q) ∧
      (∀ k, (∃ l : Unit → Bool, ∀ p, ρ k p = l (ctx p)) ∨
        ((∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)) ∧
          ∃ c : Bool, ∀ p, (∀ w, reach w ≠ p) → ρ k p = c)) ∧
      (∀ i p, hop (i, false) (hop (i, true) p) = p) ∧
      hop (i0, true) none = none ∧
      ¬ ∀ p, ∃ w, reach w = p := by
  set step : Fin d × Bool → Fin d → ℤ := fun h => if h.2 then Pi.single h.1 1 else -Pi.single h.1 1 with hstep
  set cnt : List (Fin d × Bool) → Fin d → ℤ := fun w => (w.map step).sum with hcnt
  have hc0 : cnt [] = 0 := by simp [hcnt]
  have hcc : ∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w := by
    intro h w
    simp [hcnt, hstep]
  have ex := every_whole_point_is_the_count_of_some_run cnt hc0 hcc
  refine ⟨fun h p => p.map (fun v => step h + v), fun w => some (cnt w), cnt,
    fun k p => decide (k = p), fun _ => (), by simp [hc0], fun h w => by simp [hcc, hstep], hc0, hcc,
    fun p q h => ?_, fun _ _ => rfl, fun k => Or.inr ⟨⟨fun v => decide (k = some v), fun w => rfl⟩,
      decide (k = none), fun p hp => ?_⟩, fun i p => ?_, rfl, fun hc => ?_⟩
  · simpa using h p
  · cases p with
    | none => rfl
    | some v =>
      obtain ⟨w, hw⟩ := ex v
      exact absurd (show some (cnt w) = some v by rw [hw]) (hp w)
  · cases p with
    | none => rfl
    | some v => simp [hstep]
  · obtain ⟨w, hw⟩ := hc none
    simp at hw

/-- **4. Control: without ways that go back, one world fails.** -/
theorem control_a_place_more_whose_every_hop_leads_to_the_start_meets_the_rest_and_is_reached_by_no_run
    (d : ℕ) (i0 : Fin d) :
    ∃ (hop : Fin d × Bool → Option (Fin d → ℤ) → Option (Fin d → ℤ))
      (reach : List (Fin d × Bool) → Option (Fin d → ℤ)) (cnt : List (Fin d × Bool) → Fin d → ℤ)
      (ρ : Option (Fin d → ℤ) → Option (Fin d → ℤ) → Bool) (ctx : Option (Fin d → ℤ) → Unit),
      reach [] = some 0 ∧ (∀ h w, reach (h :: w) = hop h (reach w)) ∧ cnt [] = 0 ∧
      (∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w) ∧
      (∀ p q, (∀ k, ρ k p = ρ k q) → p = q) ∧ (∀ p q, ctx p = ctx q) ∧
      (∀ k, (∃ l : Unit → Bool, ∀ p, ρ k p = l (ctx p)) ∨
        ((∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)) ∧
          ∃ c : Bool, ∀ p, (∀ w, reach w ≠ p) → ρ k p = c)) ∧
      (∀ h p, hop h p ≠ p) ∧
      hop (i0, false) (hop (i0, true) none) ≠ none ∧
      ¬ ∀ p, ∃ w, reach w = p := by
  set step : Fin d × Bool → Fin d → ℤ := fun h => if h.2 then Pi.single h.1 1 else -Pi.single h.1 1 with hstep
  set cnt : List (Fin d × Bool) → Fin d → ℤ := fun w => (w.map step).sum with hcnt
  have hc0 : cnt [] = 0 := by simp [hcnt]
  have hcc : ∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w := by
    intro h w
    simp [hcnt, hstep]
  have ex := every_whole_point_is_the_count_of_some_run cnt hc0 hcc
  refine ⟨fun h p => some (step h + p.getD 0), fun w => some (cnt w), cnt,
    fun k p => decide (k = p), fun _ => (), by simp [hc0], fun h w => by simp [hcc, hstep], hc0, hcc,
    fun p q h => ?_, fun _ _ => rfl, fun k => Or.inr ⟨⟨fun v => decide (k = some v), fun w => rfl⟩,
      decide (k = none), fun p hp => ?_⟩, fun h p e => ?_, by simp, fun hc => ?_⟩
  · simpa using h p
  · cases p with
    | none => rfl
    | some v =>
      obtain ⟨w, hw⟩ := ex v
      exact absurd (show some (cnt w) = some v by rw [hw]) (hp w)
  · cases p with
    | none => simp at e
    | some v =>
      have e1 := congrFun (Option.some.inj e) h.1
      obtain ⟨i, s⟩ := h
      cases s <;> simp [hstep] at e1
  · obtain ⟨w, hw⟩ := hc none
    simp at hw

/-- **5. So, with those three in place of one world, the places are the whole points less the periods.** -/
theorem so_with_them_in_place_of_one_world_the_places_are_the_whole_points_less_the_periods
    {P C ι : Type*} {d : ℕ}
    (hop : Fin d × Bool → P → P) (o : P)
    (reach : List (Fin d × Bool) → P) (cnt : List (Fin d × Bool) → Fin d → ℤ)
    (hr0 : reach [] = o) (hrc : ∀ h w, reach (h :: w) = hop h (reach w))
    (hc0 : cnt [] = 0)
    (hcc : ∀ h w, cnt (h :: w) = (if h.2 then Pi.single h.1 1 else -Pi.single h.1 1) + cnt w)
    (ρ : ι → P → Bool) (ctx : P → C)
    (hB01 : ∀ p q, (∀ k, ρ k p = ρ k q) → p = q) (hA : ∀ p q, ctx p = ctx q)
    (hkindAll : ∀ k, (∃ l : C → Bool, ∀ p, ρ k p = l (ctx p)) ∨
      ((∃ f : (Fin d → ℤ) → Bool, ∀ w, ρ k (reach w) = f (cnt w)) ∧
        ∃ c : Bool, ∀ p, (∀ w, reach w ≠ p) → ρ k p = c))
    (hback : ∀ i p, hop (i, false) (hop (i, true) p) = p)
    (hmove : ∀ h p, hop h p ≠ p) (i0 : Fin d) :
    ∃ φ : (Fin d → ℤ) → P, Function.Surjective φ ∧ φ 0 = o ∧ (∀ w, φ (cnt w) = reach w) ∧
      (∀ i v, φ (v + Pi.single i 1) = hop (i, true) (φ v)) ∧
      (∀ i v, φ (v - Pi.single i 1) = hop (i, false) (φ v)) ∧
      (∀ u v, φ u = φ v ↔ φ (u - v) = o) :=
  so_the_places_are_the_whole_points_less_the_periods hop o reach cnt hr0 hrc hc0 hcc
    (where_runs_read_nothing_unreached_ways_go_back_and_hops_move_every_place_is_reached hop reach cnt hrc
      ρ ctx hB01 hA hkindAll hback hmove i0)
    ρ ctx hB01 hA (fun k => (hkindAll k).imp id (fun h => h.1))

end APFPaper6.OneWorld
