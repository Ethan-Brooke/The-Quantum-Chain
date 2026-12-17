/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 745; research, record 196)
name: APFOne_the_rooms_records_do_not_tell_where_a_way_is_a_run_round_a_cube_draws_its_first_record_again_and_a_making_reads_the_place_exactly_along_every_open_run
title: The room's records do not tell where a way is: a run round a cube draws its first record again; and a making
 reads the place exactly, along every open run
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 16:24 Pacific: "Yes", to start on the grid's end. Auditor 173, step 2:
 separate the reached point from the complete room; give the exact map to place observations, prove that the motion
 descends and that the selected end consumes only those observations. Records 208 and 210 (a making's record read as
 its axis and side; a place's records the marks it keeps, each read by its oriented multiplicity) and record 212 (a
 point is what a place's kept marks tell). Used: rows 1596, 1600 and 1603 (a run's word and the joint it leaves; no
 word erases a record; what a word leaves drawn).
status: PROVED for the worlds as supplied; research row under record 196. No claim beyond the statement.
statement: (1) From the occupant at the origin, runC6 (round a cube and back) and runC7 (one hop more) have every side
 open; runC6 leaves the pair of places at the origin, runC7 leaves the first way at oneUp; what each carries is not
 nothing. (2) The two runs' words keep one set of records: the seventh making keeps again recOne, the first making's
 record. (3) From any state, what a word leaves drawn is what was drawn before or what the word keeps. (4) So the two
 states after the runs keep one set of records, while the field holds the first way at the origin in one and at
 oneUp in the other. (5) From a joint at one pair of places that is not nothing, a making of the first way runs at a
 place, on some side, exactly at the first place of the pair. (6) So no reading of the room's records alone tells
 the two states apart, and the makings of the first way at the origin and at oneUp do. (7) Along every open run from
 the occupant, a making of the first way runs exactly at the place the run reaches. (8) The place so read takes row
 1603's runs A and B alike.
note: What it means for the grid's end. The room's records are drawn or not: a record made again is the record. So
 what the room keeps cannot count a mark twice, and from seven hops on a run's oriented count is not what its
 records keep (4). No map from the room's records to places moves by the hop along the runs (6): the place cannot
 be read from the room's kept marks as records 208, 210 and 212 read a place, unless a record can be drawn more
 than once. The place is read by the field, through the original one-fragment words that make a way's mark: (5) and
 (7) give the exact map to place observations, and the motion descends along every open run. WHAT IT DOES NOT SHOW.
 That the selected grid end consumes only these observations; the second way; that reading the place by makings does
 not lean on the supplied grid's own coordinates, which the grid's end is meant to give. The search over every run
 of up to twelve hops of the first way, and up to eight of both, is computed, not in Lean: the first redraw is at
 seven hops. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ARunOfTheFirstWayRoundACubeAndBackAndTheSameRunWithOneHopMoreWhoseMakingDrawsAgainTheFirstHopsRecord
import Theorems.Thm_APFOne_on_the_occupants_run_sector_condition_two_fails_two_runs_leave_one_field_and_two_original_objects_and_at_launch_the_occupant_is_in_step_under_neither_reading

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6
open APFSib.MobiusOccupant.JointRuns APFOne.TiedHops

namespace APFOne.Redraw

open APFOne.RunSector (origin)

/-- 1a. Both runs have every side open. -/
theorem both_runs_have_every_side_open : AllOpenJ TwoWays.singlet runC6 ∧ AllOpenJ TwoWays.singlet runC7 := by
  constructor <;>
    simp (config := {decide := true}) [runC6, runC7, AllOpenJ, TwoWays.singlet]

/-- 1b. Where the runs leave the pair of places: runC6 at the origin, runC7 with the first way at `oneUp`. -/
theorem where_the_runs_end :
    jointReach (jointRunOf (0, 0) runC6) (origin, origin) = (origin, origin) ∧
      jointReach (jointRunOf (0, 0) runC7) (origin, origin) = (oneUp, origin) := by
  constructor <;> decide

/-- 1c. What an open run carries is not nothing. -/
theorem what_an_open_run_carries_is_not_nothing (r : List (Bool × Bool)) :
    ∀ (c : TiedGrid.Ctx) (J : TwoWays.Joint2), J ≠ TwoWaysGrid.zeroJ → AllOpenJ J r →
      jointCarried (jointRunOf c r) J ≠ TwoWaysGrid.zeroJ := by
  induction r with
  | nil => intro c J hJ _; exact hJ
  | cons h r ih =>
    intro c J _ hall
    obtain ⟨w, s⟩ := h
    obtain ⟨h1, h2⟩ := hall
    have e : jointCarried (jointRunOf c ((w, s) :: r)) J =
        jointCarried (jointRunOf (nextCtx w c) r) (carriedBy w s J) := by
      cases w <;> rfl
    rw [e]
    exact ih (nextCtx w c) (carriedBy w s J) h1 h2

theorem the_singlet_is_not_nothing : TwoWays.singlet ≠ TwoWaysGrid.zeroJ := by decide

/-- 2. The two runs' words keep one set of records: the seventh making keeps again the first making's record. -/
theorem the_two_words_keep_one_set_of_records :
    keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag (0, 0)
        (jointRunWord (0, 0) (origin, origin) runC7).2 =
      keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag (0, 0)
        (jointRunWord (0, 0) (origin, origin) runC6).2 := by
  decide

theorem the_first_making_keeps_recOne :
    recOne ∈ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag (0, 0)
      (jointRunWord (0, 0) (origin, origin) runC6).2 := by
  decide

/-- 3. From any state, what a word leaves drawn is what was drawn before or what the word keeps. -/
theorem after_a_word_the_records_are_those_drawn_before_and_those_it_keeps (g0 : TiedGrid.Ctx) {g g' : TiedGrid.Ctx}
    (W : Word TiedGrid.Fr g g') (x y : TiedGrid.St) (h : Executes TiedGrid.step W x y) (r : TiedGrid.Rc) :
    y.1 r = (x.1 r || decide (r ∈ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 W)) := by
  cases hy : y.1 r with
  | true =>
    rcases APFOne.RunSector.after_a_word_a_drawn_record_was_drawn_or_kept g0 W x y h r hy with h0 | h0
    · simp [h0]
    · simp [h0]
  | false =>
    have h1 : x.1 r = false := by
      cases hx : x.1 r with
      | false => rfl
      | true =>
        have := APFOne.TiedHops.no_word_of_the_tied_grid_erases_a_record W x y h r hx
        rw [hy] at this
        exact absurd this Bool.false_ne_true
    have h2 : r ∉ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 W := fun hk => by
      have := APFOne.RunSector.after_a_word_every_record_it_keeps_is_drawn g0 W x y h r hk
      rw [hy] at this
      exact Bool.false_ne_true this
    simp [h1, h2]

/-- 4. The two states after the runs keep one set of records, while the field holds the first way at the origin in
one and at `oneUp` in the other. -/
theorem the_two_states_keep_one_set_of_records_and_hold_the_first_way_at_two_places :
    ∃ y6 y7 : TiedGrid.St,
      Executes TiedGrid.step (jointRunWord (0, 0) (origin, origin) runC6).2 (TiedGrid.occ origin) y6 ∧
      Executes TiedGrid.step (jointRunWord (0, 0) (origin, origin) runC7).2 (TiedGrid.occ origin) y7 ∧
      y6.1 = y7.1 ∧
      y6.2 = TwoWaysGrid.onlyAtJ origin origin (jointCarried (jointRunOf (0, 0) runC6) TwoWays.singlet) ∧
      y7.2 = TwoWaysGrid.onlyAtJ oneUp origin (jointCarried (jointRunOf (0, 0) runC7) TwoWays.singlet) ∧
      y6.2 ≠ y7.2 := by
  obtain ⟨h6, h7⟩ := both_runs_have_every_side_open
  obtain ⟨y6, hy6, hf6⟩ := a_run_of_hops_of_both_ways_with_every_side_open_leaves_one_joint_where_the_run_reaches
    runC6 (0, 0) (origin, origin) TwoWays.singlet (TiedGrid.occ origin) rfl h6
  obtain ⟨y7, hy7, hf7⟩ := a_run_of_hops_of_both_ways_with_every_side_open_leaves_one_joint_where_the_run_reaches
    runC7 (0, 0) (origin, origin) TwoWays.singlet (TiedGrid.occ origin) rfl h7
  obtain ⟨e6, e7⟩ := where_the_runs_end
  rw [e6] at hf6
  rw [e7] at hf7
  have n7 := what_an_open_run_carries_is_not_nothing runC7 (0, 0) TwoWays.singlet the_singlet_is_not_nothing h7
  refine ⟨y6, y7, hy6, hy7, ?_, hf6, hf7, ?_⟩
  · funext r
    rw [after_a_word_the_records_are_those_drawn_before_and_those_it_keeps (0, 0) _ _ y6 hy6 r,
      after_a_word_the_records_are_those_drawn_before_and_those_it_keeps (0, 0) _ _ y7 hy7 r,
      the_two_words_keep_one_set_of_records]
  · intro e
    have k := congrFun (congrFun e oneUp) origin
    rw [hf6, hf7] at k
    have hne : oneUp ≠ origin := by decide
    simp only [TwoWaysGrid.onlyAtJ, hne, false_and, and_self, ↓reduceIte] at k
    exact n7 k.symm

/-- 5. From a joint at one pair of places that is not nothing, a making of the first way runs at a place, on some
side, exactly at the first place of the pair. -/
theorem a_making_of_the_first_way_runs_somewhere_exactly_where_the_joint_is (p q p' : V3) (J : TwoWays.Joint2)
    (hJ : J ≠ TwoWaysGrid.zeroJ) :
    (∃ s, TwoWaysGrid.openAt true p' s (TwoWaysGrid.onlyAtJ p q J)) ↔ p' = p := by
  constructor
  · rintro ⟨s, q', hq'⟩
    by_contra hne
    have hz : TwoWaysGrid.onlyAtJ p q J p' q' = TwoWaysGrid.zeroJ := by
      simp only [TwoWaysGrid.onlyAtJ]
      rw [if_neg (fun h => hne h.1)]
    rw [hz] at hq'
    cases s <;> exact hq' rfl
  · intro e
    rw [e]
    have key : ∀ s, TwoWays.firstOpen s J → TwoWaysGrid.openAt true p s (TwoWaysGrid.onlyAtJ p q J) := by
      intro s hs
      refine ⟨q, ?_⟩
      show TwoWays.firstOpen s (if p = p ∧ q = q then J else TwoWaysGrid.zeroJ)
      rw [if_pos ⟨rfl, rfl⟩]
      exact hs
    by_cases h1 : J.1 = ⟨0, 0, 0, 0⟩
    · refine ⟨false, key false ?_⟩
      intro h2
      exact hJ (Prod.ext h1 h2)
    · exact ⟨true, key true h1⟩

/-- 6. So no reading of the room's records alone tells the two states apart, and the makings of the first way at the
origin and at `oneUp` do. -/
theorem no_reading_of_the_records_alone_tells_where_the_first_way_is :
    ∃ y6 y7 : TiedGrid.St,
      Executes TiedGrid.step (jointRunWord (0, 0) (origin, origin) runC6).2 (TiedGrid.occ origin) y6 ∧
      Executes TiedGrid.step (jointRunWord (0, 0) (origin, origin) runC7).2 (TiedGrid.occ origin) y7 ∧
      (∀ (β : Type) (π : (TiedGrid.Rc → Bool) → β), π y6.1 = π y7.1) ∧
      ((∃ s, TwoWaysGrid.openAt true origin s y6.2) ∧ ¬ ∃ s, TwoWaysGrid.openAt true origin s y7.2) ∧
      ((∃ s, TwoWaysGrid.openAt true oneUp s y7.2) ∧ ¬ ∃ s, TwoWaysGrid.openAt true oneUp s y6.2) := by
  obtain ⟨y6, y7, hy6, hy7, hb, hf6, hf7, -⟩ :=
    the_two_states_keep_one_set_of_records_and_hold_the_first_way_at_two_places
  obtain ⟨h6, h7⟩ := both_runs_have_every_side_open
  have n6 := what_an_open_run_carries_is_not_nothing runC6 (0, 0) TwoWays.singlet the_singlet_is_not_nothing h6
  have n7 := what_an_open_run_carries_is_not_nothing runC7 (0, 0) TwoWays.singlet the_singlet_is_not_nothing h7
  have r6 := fun p' => a_making_of_the_first_way_runs_somewhere_exactly_where_the_joint_is origin origin p' _ n6
  have r7 := fun p' => a_making_of_the_first_way_runs_somewhere_exactly_where_the_joint_is oneUp origin p' _ n7
  have hne : oneUp ≠ origin := by decide
  refine ⟨y6, y7, hy6, hy7, fun β π => by rw [hb], ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hf6]; exact (r6 origin).2 rfl
  · rw [hf7, r7 origin]; exact fun h => hne h.symm
  · rw [hf7]; exact (r7 oneUp).2 rfl
  · rw [hf6, r6 oneUp]; exact hne

/-- 7. Along every open run from the occupant, a making of the first way runs exactly at the place the run reaches. -/
theorem along_every_open_run_a_making_of_the_first_way_runs_exactly_where_the_run_reaches (p0 : V3)
    (r : List (Bool × Bool)) (hr : AllOpenJ TwoWays.singlet r) :
    ∃ y : TiedGrid.St, Executes TiedGrid.step (jointRunWord (0, 0) (p0, p0) r).2 (TiedGrid.occ p0) y ∧
      ∀ p', (∃ s, TwoWaysGrid.openAt true p' s y.2) ↔ p' = (jointReach (jointRunOf (0, 0) r) (p0, p0)).1 := by
  obtain ⟨y, hy, hf⟩ := a_run_of_hops_of_both_ways_with_every_side_open_leaves_one_joint_where_the_run_reaches
    r (0, 0) (p0, p0) TwoWays.singlet (TiedGrid.occ p0) rfl hr
  refine ⟨y, hy, fun p' => ?_⟩
  rw [hf]
  exact a_making_of_the_first_way_runs_somewhere_exactly_where_the_joint_is _ _ p' _
    (what_an_open_run_carries_is_not_nothing r (0, 0) TwoWays.singlet the_singlet_is_not_nothing hr)

/-- 8. The place so read takes row 1603's runs A and B alike. -/
theorem the_place_read_by_makings_takes_runs_A_and_B_alike :
    ∃ yA yB : TiedGrid.St,
      Executes TiedGrid.step (jointRunWord (0, 0) (origin, origin) APFOne.RunSector.runA).2 (TiedGrid.occ origin) yA ∧
      Executes TiedGrid.step (jointRunWord (0, 0) (origin, origin) APFOne.RunSector.runB).2 (TiedGrid.occ origin) yB ∧
      (∀ p', (∃ s, TwoWaysGrid.openAt true p' s yA.2) ↔ (∃ s, TwoWaysGrid.openAt true p' s yB.2)) ∧
      yA.1 APFOne.RunSector.recA ≠ yB.1 APFOne.RunSector.recA := by
  obtain ⟨yA, yB, hA, hB, hf, hrA, hrB⟩ := APFOne.RunSector.the_two_states_after_the_runs
  refine ⟨yA, yB, hA, hB, fun p' => by rw [hf], ?_⟩
  rw [hrA, hrB]
  decide

end APFOne.Redraw
