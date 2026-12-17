/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 721; research, record 196)
name: APFOne_on_the_grid_world_a_making_after_a_tick_runs_only_where_its_side_went_so_a_runs_places_are_fixed_by_its_place_free_records_and_the_place_reached_is_their_oriented_count
title: On the grid world, a making after a tick runs only where its side went; so a run's places are fixed by its
 place-free records, and the place reached is their oriented count
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 10:24 Pacific: "yes", to step 3's check of the plan for deriving the
 grid. Built on the grid world of Def_APFPaper6_MarksOnTheGrid and on runCount (row 1571).
status: PROVED (standard axioms), of the SUPPLIED grid world.
statement: in words. Start from a state whose field is held at one place o (as after any making).
 1. Steps along an axis: behind after ahead is where one began, and ahead after behind.
 2. After a tick from context c, a making on side s runs only at the place one step from o along axis c + 1 on that
    side: ahead on the first side, behind on the second. The world's own condition, that a making runs only where
    its side is open, fixes the place.
 3. After any making the field is held at the making's place alone.
 4. So in a run of hops, each a tick and then a making that runs, the run's records are fixed by their place-free
    parts: the list of places and sides is the places that the sides give from o, paired with the sides; and the
    field at the end is held at the last of those places.
 5. A step moves one coordinate by one: along its axis, up on the first side and down on the second.
 6. The place a run's sides reach is o moved, axis by axis, by the oriented count of the run's place-free records
    (each making's axis and side).
 7. So the place where a run of hops ends is o plus the oriented count of its place-free records.
note: What it shows, for step 3 of the plan. On the grid world as typed, the place in a making's record (place,
 axis, side) carries nothing the place-free records and the start do not: given where the field was held and the
 makings' axes and sides, every making's place is forced (2, 4), and the place reached is the oriented count of the
 place-free records (6, 7), which is the reading of row 1574 (places as the oriented count of kept marks) with
 marks the makings' axes and sides. It does not drop the place from the record: whether a making's record may be
 read as its axis and side alone is the author's question, put only after this check. The grid world, with its
 positions, is supplied. Research row: not an installed count change (record 196). No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ARunOfHopsOnTheGridWorldEachATickThenAMakingThatRunsItsPlaceFreeRecordsAndThePlacesTheyGive
import Definitions.Def_APFOne_TheGridWithAnEdgeRunsThatCanBeMadeTheCountOfARunAndAWorldWhereRunsAreBoundedInLength
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFOne.GridWithAnEdge

namespace APFOne.PlaceFreeRecords

/-- 1. Behind after ahead is where one began. -/
theorem behind_after_ahead (k : Fin 3) (p : V3) : behind k (ahead k p) = p := by
  fin_cases k <;> simp [behind, ahead]

/-- 1. Ahead after behind is where one began. -/
theorem ahead_after_behind (k : Fin 3) (p : V3) : ahead k (behind k p) = p := by
  fin_cases k <;> simp [behind, ahead]

/-- **2. A making after a tick runs only where its side went.** -/
theorem a_making_after_a_tick_runs_only_where_its_side_went (c : Fin 3) (x : St) (o : V3) (q : Num4)
    (hx : x.2 = onlyAt o q) (a : V3) (s : Bool) (hrun : runs (Fr.mk a (c + 1) s) (act (Fr.tick c) x)) :
    a = step (c + 1) s o := by
  simp only [runs, act, hx] at hrun
  cases s
  · by_contra hne
    have hne' : ahead (c + 1) a ≠ o := by
      intro h
      apply hne
      simp only [step, Bool.false_eq_true, if_false]
      rw [← h, behind_after_ahead]
    simp [tickField, onlyAt, hne', APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.SideOpen] at hrun
  · by_contra hne
    have hne' : behind (c + 1) a ≠ o := by
      intro h
      apply hne
      simp only [step, if_true]
      rw [← h, ahead_after_behind]
    simp [tickField, onlyAt, hne', APFPaper6.MarkWorld.relay, APFPaper6.MarkWorld.SideOpen] at hrun

/-- **3. After any making the field is held at the making's place alone.** -/
theorem after_a_making_the_field_is_held_at_its_place (a : V3) (k : Fin 3) (s : Bool) (z : St) :
    (act (Fr.mk a k s) z).2 = onlyAt a (APFPaper6.MarkWorld.partOn s (z.2 a)) := rfl

/-- **4. A run's records are fixed by their place-free parts.** -/
theorem a_runs_records_are_fixed_by_their_place_free_parts {c : Fin 3} {x : St} {L : List (V3 × Bool)}
    {y : St} (h : HopRun c x L y) :
    ∀ (o : V3) (q : Num4), x.2 = onlyAt o q →
      L = (placesFrom c o (L.map Prod.snd)).zip (L.map Prod.snd) ∧
        ∃ q' : Num4, y.2 = onlyAt (lastPlace c o (L.map Prod.snd)) q' := by
  induction h with
  | nil c x =>
    intro o q hx
    exact ⟨rfl, q, hx⟩
  | cons c x a s L y hrun _ ih =>
    intro o q hx
    have ha := a_making_after_a_tick_runs_only_where_its_side_went c x o q hx a s hrun
    obtain ⟨hL, q', hy⟩ := ih a _ (after_a_making_the_field_is_held_at_its_place a (c + 1) s _)
    subst ha
    refine ⟨?_, q', ?_⟩
    · simp only [List.map_cons, placesFrom, List.zip_cons_cons]
      rw [← hL]
    · simpa only [List.map_cons, lastPlace] using hy

/-- **5. A step moves one coordinate by one.** -/
theorem a_step_moves_one_coordinate_by_one (k j : Fin 3) (s : Bool) (p : V3) :
    coord j (step k s p) = coord j p + (if s = true then (Pi.single k 1 : Fin 3 → ℤ) else -Pi.single k 1) j := by
  fin_cases k <;> fin_cases j <;> cases s <;> simp [step, ahead, behind, coord] <;> ring

/-- **6. The place a run's sides reach is the start moved by the oriented count of its place-free records.** -/
theorem the_place_reached_is_the_start_moved_by_the_oriented_count_of_the_place_free_records
    (ss : List Bool) : ∀ (c : Fin 3) (o : V3) (j : Fin 3),
      coord j (lastPlace c o ss) = coord j o + runCount (recordsOf c ss) j := by
  induction ss with
  | nil => intro c o j; simp [lastPlace, recordsOf, runCount]
  | cons s ss ih =>
    intro c o j
    simp only [lastPlace, recordsOf, runCount, Pi.add_apply]
    rw [ih, a_step_moves_one_coordinate_by_one]
    ring

/-- **7. So the place where a run of hops ends is the start plus the oriented count of its place-free records.** -/
theorem where_a_run_of_hops_ends_is_the_start_plus_the_oriented_count_of_its_place_free_records {c : Fin 3}
    {x : St} {L : List (V3 × Bool)} {y : St} (h : HopRun c x L y) (o : V3) (q : Num4) (hx : x.2 = onlyAt o q) :
    ∃ (p : V3) (q' : Num4), y.2 = onlyAt p q' ∧
      ∀ j, coord j p = coord j o + runCount (recordsOf c (L.map Prod.snd)) j := by
  obtain ⟨-, q', hy⟩ := a_runs_records_are_fixed_by_their_place_free_parts h o q hx
  exact ⟨_, q', hy, the_place_reached_is_the_start_moved_by_the_oriented_count_of_the_place_free_records _ c o⟩

end APFOne.PlaceFreeRecords
