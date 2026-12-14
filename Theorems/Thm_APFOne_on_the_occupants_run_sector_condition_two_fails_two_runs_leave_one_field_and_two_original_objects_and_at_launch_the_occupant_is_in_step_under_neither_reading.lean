/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 740; research, record 196)
name: APFOne_on_the_occupants_run_sector_condition_two_fails_two_runs_leave_one_field_and_two_original_objects_and_at_launch_the_occupant_is_in_step_under_neither_reading
title: On the occupant's run sector, condition 2 fails: two runs leave one field and two original objects; and at
 launch the occupant is in step under neither reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 14:30 Pacific: "proceed", to derive record 156's exit (ii) in the
 Auditor's restricted form (Auditor 172): steps 1 and 2 of this seat's plan of 14:27. Condition 2 is "no member
 record distinguishes the proposed representatives", that is D-OM on the family map; condition 1 is the family
 identification. Used: B29a and B29b (rows 1595 to 1597); row 1600 (no word erases a record); row 538 (the reading of
 an original object by a word); the one world's in-steps (APFOne.Agree; InStepOne, row 1509).
status: PROVED for the worlds as supplied; research row under record 196. No claim beyond the statement.
statement: (1) After a word of the tied grid, every record the word keeps is drawn; and every record drawn was drawn
 before or is one the word keeps. (2) From the occupant at the origin, the two runs of six hops of the first way
 (runA, runB) both have every side open, end at the first context, and leave one field: the same joint at the same
 pair of places. (3) runA keeps recA; runB does not; the occupant does not draw it. (4) So after runA recA is drawn,
 and after runB it is not. (5) Two ticks of the first way then the reading of recA, a word of one record, executes
 after runA and not after runB. (6) So the two states after the runs have one field and are two original objects of
 the tied grid at the first context, for every capacity of at least one; both are reached from the occupant by
 words in the class when the capacity is at least six. (7) So every family map that reads only the field gives the
 two one family, and D-OM fails through it on the occupant's run sector. (8) The same in the one world at gTwo, from
 the occupant's state, the marks as they were. (9) At launch the occupant is in step under neither reading, at any
 pair of places: the modulators' number has a part of one or minus one where the tied joint's row has nought.
note: What it means for exit (ii). Condition 2 cannot be proved on the whole run sector from the occupant: records
 kept along a run tell apart runs that leave one field. So the restricted permission is a theorem only on sectors
 where member records do not distinguish the representatives (for instance, one record set), and there D-OM is
 immediate. This seat's search (not in Lean) finds the same with records read without their places (record 208),
 from eight hops on. Condition 1 is not given by in-step at launch (9); it rests on record 197. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TwoRunsOfSixHopsOfTheFirstWayFromTheOccupantOneRecordTheFirstKeepsAndTheSecondDoesNotAndAWordThatReadsIt
import Theorems.Thm_APFOne_moving_the_world_is_no_word_from_the_occupant_every_word_keeps_the_pairs_record_at_p0_which_the_move_drops_and_no_run_of_hops_leaves_the_tied_joint_anywhere
import Theorems.Thm_APFOccupant_the_end_at_one_tally_on_the_original_occupant_its_object_and_records_pinned_B01s_premise_proved_and_its_record_premise_exactly_D_OM_on_the_family_map
import Theorems.Thm_APFSib_the_grid_world_is_the_grid_of_families_of_held_rings_by_one_plus_i_each_raw_unit_is_one_held_ring_and_the_calibration_keeps_every_record_guard_and_step
import Definitions.Def_APFSib_InStepWithOneRingTheRawJointRowCalibratedOnTheSecondWayIsTheOccupantsNumberAndTheFirstWaysOneRingAndTwoRings

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6
open APFSib.MobiusOccupant.JointRuns APFOne.TiedHops

namespace APFOne.RunSector

/-- 1. After a word of the tied grid, every record the word keeps is drawn. -/
theorem after_a_word_every_record_it_keeps_is_drawn (g0 : TiedGrid.Ctx) {g g' : TiedGrid.Ctx}
    (W : Word TiedGrid.Fr g g') :
    ∀ (x y : TiedGrid.St), Executes TiedGrid.step W x y →
      ∀ r ∈ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 W, y.1 r = true := by
  induction W with
  | nil g =>
    intro x y _ r hr
    exact absurd hr (Finset.notMem_empty r)
  | cons f W ih =>
    intro x y hW r hr
    obtain ⟨z, ⟨hrun, hz⟩, hrest⟩ := hW
    subst hz
    have hr' : r ∈ TiedGrid.kf f ∪ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 W := hr
    rcases Finset.mem_union.mp hr' with hf | hw
    · apply no_word_of_the_tied_grid_erases_a_record W _ y hrest r
      cases f with
      | rd w p s =>
        rw [Finset.mem_singleton.mp hf]; exact hrun
      | rdPair p u =>
        rw [Finset.mem_singleton.mp hf]; exact hrun
      | mk w p s =>
        rw [Finset.mem_singleton.mp hf]
        show Function.update x.1 (TiedGrid.wayRec w _ p s) true (TiedGrid.wayRec w _ p s) = true
        simp
      | mkPair p u =>
        rw [Finset.mem_singleton.mp hf]
        show Function.update x.1 (TiedGrid.pairRec _ p u) true (TiedGrid.pairRec _ p u) = true
        simp
      | tick1 => exact absurd hf (Finset.notMem_empty r)
      | tick2 => exact absurd hf (Finset.notMem_empty r)
    · exact ih _ y hrest r hw

theorem after_a_fragment_a_drawn_record_was_drawn_or_kept {g g' : TiedGrid.Ctx} (f : TiedGrid.Fr g g')
    (x : TiedGrid.St) (r : TiedGrid.Rc) (h : (TiedGrid.act f x).1 r = true) : x.1 r = true ∨ r ∈ TiedGrid.kf f := by
  cases f with
  | rd w p s => exact Or.inl h
  | rdPair p u => exact Or.inl h
  | mk w p s =>
    by_cases e : r = TiedGrid.wayRec w g p s
    · exact Or.inr (by rw [e]; exact Finset.mem_singleton_self _)
    · left
      have h' : Function.update x.1 (TiedGrid.wayRec w g p s) true r = true := h
      rwa [Function.update_of_ne e] at h'
  | mkPair p u =>
    by_cases e : r = TiedGrid.pairRec g p u
    · exact Or.inr (by rw [e]; exact Finset.mem_singleton_self _)
    · left
      have h' : Function.update x.1 (TiedGrid.pairRec g p u) true r = true := h
      rwa [Function.update_of_ne e] at h'
  | tick1 => exact Or.inl h
  | tick2 => exact Or.inl h

/-- 1. Every record drawn after a word was drawn before or is one the word keeps. -/
theorem after_a_word_a_drawn_record_was_drawn_or_kept (g0 : TiedGrid.Ctx) {g g' : TiedGrid.Ctx}
    (W : Word TiedGrid.Fr g g') :
    ∀ (x y : TiedGrid.St), Executes TiedGrid.step W x y → ∀ r, y.1 r = true →
      x.1 r = true ∨ r ∈ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 W := by
  induction W with
  | nil g =>
    intro x y hxy r hr
    have e : x = y := hxy
    subst e
    exact Or.inl hr
  | cons f W ih =>
    intro x y hW r hr
    obtain ⟨z, ⟨-, hz⟩, hrest⟩ := hW
    subst hz
    have hk : ∀ s, s ∈ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 W →
        s ∈ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 (Word.cons f W) :=
      fun s hs => Finset.mem_union_right _ hs
    have hf : ∀ s, s ∈ TiedGrid.kf f →
        s ∈ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 (Word.cons f W) :=
      fun s hs => Finset.mem_union_left _ hs
    rcases ih _ y hrest r hr with h0 | h1
    · rcases after_a_fragment_a_drawn_record_was_drawn_or_kept f x r h0 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (hf r h2)
    · exact Or.inr (hk r h1)

/-- 2. Both runs have every side open. -/
theorem both_runs_have_every_side_open : AllOpenJ TwoWays.singlet runA ∧ AllOpenJ TwoWays.singlet runB := by
  constructor <;>
    simp (config := {decide := true}) [runA, runB, AllOpenJ, TwoWays.singlet]

/-- 2. Both runs end at the first context. -/
theorem both_runs_end_at_the_first_context :
    (jointRunWord (0, 0) (origin, origin) runA).1 = (0, 0) ∧ (jointRunWord (0, 0) (origin, origin) runB).1 = (0, 0) :=
  ⟨rfl, rfl⟩

/-- 2. Both runs leave one field: the same joint at the same pair of places. -/
theorem both_runs_leave_one_field :
    jointRunField (jointRunOf (0, 0) runA) (TwoWaysGrid.onlyAtJ origin origin TwoWays.singlet) =
      jointRunField (jointRunOf (0, 0) runB) (TwoWaysGrid.onlyAtJ origin origin TwoWays.singlet) := by
  rw [a_joint_run_carries_a_joint_at_one_pair_of_places_to_the_pair_it_reaches,
    a_joint_run_carries_a_joint_at_one_pair_of_places_to_the_pair_it_reaches]
  have e1 : jointReach (jointRunOf (0, 0) runA) (origin, origin) = jointReach (jointRunOf (0, 0) runB) (origin, origin) := by
    decide
  have e2 : jointCarried (jointRunOf (0, 0) runA) TwoWays.singlet =
      jointCarried (jointRunOf (0, 0) runB) TwoWays.singlet := rfl
  rw [e1, e2]

/-- 3. runA keeps recA; runB does not; the occupant does not draw it. -/
theorem runA_keeps_recA_and_runB_does_not :
    recA ∈ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag (0, 0)
        (jointRunWord (0, 0) (origin, origin) runA).2 ∧
      recA ∉ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag (0, 0)
        (jointRunWord (0, 0) (origin, origin) runB).2 ∧
      (TiedGrid.occ origin).1 recA = false := by
  refine ⟨by decide, by decide, ?_⟩
  show decide (recA = TiedGrid.pairRec (0, 0) origin false) = false
  decide

/-- 4. The two states after the runs: one field, recA drawn after runA and not after runB. -/
theorem the_two_states_after_the_runs :
    ∃ yA yB : TiedGrid.St,
      Executes TiedGrid.step (jointRunWord (0, 0) (origin, origin) runA).2 (TiedGrid.occ origin) yA ∧
      Executes TiedGrid.step (jointRunWord (0, 0) (origin, origin) runB).2 (TiedGrid.occ origin) yB ∧
      yA.2 = yB.2 ∧ yA.1 recA = true ∧ yB.1 recA = false := by
  obtain ⟨hA, hB⟩ := both_runs_have_every_side_open
  obtain ⟨yA, hyA, hfA⟩ := a_run_of_hops_of_both_ways_with_every_side_open_is_an_executed_word runA (0, 0)
    (origin, origin) TwoWays.singlet (TiedGrid.occ origin) rfl hA
  obtain ⟨yB, hyB, hfB⟩ := a_run_of_hops_of_both_ways_with_every_side_open_is_an_executed_word runB (0, 0)
    (origin, origin) TwoWays.singlet (TiedGrid.occ origin) rfl hB
  obtain ⟨kA, kB, ko⟩ := runA_keeps_recA_and_runB_does_not
  refine ⟨yA, yB, hyA, hyB, ?_, ?_, ?_⟩
  · rw [hfA, hfB, both_runs_leave_one_field]
  · exact after_a_word_every_record_it_keeps_is_drawn (0, 0) _ _ yA hyA recA kA
  · by_contra hne
    have ht : yB.1 recA = true := by simpa using hne
    rcases after_a_word_a_drawn_record_was_drawn_or_kept (0, 0) _ _ yB hyB recA ht with h | h
    · rw [ko] at h; exact Bool.false_ne_true h
    · exact kB h

/-- 5. The reading word keeps one record, recA. -/
theorem the_reading_word_keeps_recA :
    keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag (0, 0) readsRecA = {recA} := by
  decide

/-- 5. The reading word executes from a state exactly when the state draws recA. -/
theorem the_reading_word_executes_exactly_when_recA_is_drawn (x : TiedGrid.St) :
    (∃ z, Executes TiedGrid.step readsRecA x z) ↔ x.1 recA = true := by
  constructor
  · rintro ⟨z, z1, ⟨-, rfl⟩, z2, ⟨-, rfl⟩, z3, ⟨hr, -⟩, -⟩
    exact hr
  · intro h
    exact ⟨_, _, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, _, ⟨h, rfl⟩, rfl⟩

/-- 6. So the two states after the runs have one field and are two original objects of the tied grid at the first
context, for every capacity of at least one. -/
theorem the_two_states_are_two_original_objects (C : NNReal) (hC : 1 ≤ C) (yA yB : TiedGrid.St)
    (hA : yA.1 recA = true) (hB : yB.1 recA = false) :
    APFB01.physicalClass (TiedGrid.InClass C (0, 0)) yA ≠ APFB01.physicalClass (TiedGrid.InClass C (0, 0)) yB := by
  intro e
  have hbill : TiedGrid.calibration (0, 0) (TiedGrid.resource (0, 0) ⟨(2, 0), readsRecA⟩) ≤ TiedGrid.cap C (0, 0) := by
    show (((keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag (0, 0) readsRecA).card : ℕ) : NNReal) ≤ C
    rw [the_reading_word_keeps_recA, Finset.card_singleton]
    exact_mod_cast hC
  have cA : TiedGrid.InClass C (0, 0) yA ⟨(2, 0), readsRecA⟩ :=
    ⟨(the_reading_word_executes_exactly_when_recA_is_drawn yA).2 hA, hbill⟩
  have cB : ¬ TiedGrid.InClass C (0, 0) yB ⟨(2, 0), readsRecA⟩ := by
    rintro ⟨hx, -⟩
    have := (the_reading_word_executes_exactly_when_recA_is_drawn yB).1 hx
    rw [hB] at this
    exact Bool.false_ne_true this
  have er := congrArg (APFOccupant.OnTheOriginal.profileReading TiedGrid.step TiedGrid.resource TiedGrid.calibration
    (TiedGrid.cap C) (0, 0) ⟨(2, 0), readsRecA⟩) e
  rw [APFOccupant.OnTheOriginal.reading_a_class, APFOccupant.OnTheOriginal.reading_a_class] at er
  exact cB ((decide_eq_decide.1 er).1 cA)

/-- 6. Both are reached from the occupant by words in the class when the capacity is at least six. -/
theorem both_run_words_are_in_the_class (C : NNReal) (hC : (6 : NNReal) ≤ C) :
    TiedGrid.InClass C (0, 0) (TiedGrid.occ origin) (jointRunWord (0, 0) (origin, origin) runA) ∧
      TiedGrid.InClass C (0, 0) (TiedGrid.occ origin) (jointRunWord (0, 0) (origin, origin) runB) := by
  obtain ⟨hA, hB⟩ := both_runs_have_every_side_open
  have h6 : ∀ r : List (Bool × Bool), r.length = 6 → (r.length : NNReal) ≤ C := by
    intro r hr; rw [hr]; exact_mod_cast hC
  exact ⟨a_run_of_hops_of_both_ways_with_every_side_open_is_in_the_class C runA (0, 0) (origin, origin)
      TwoWays.singlet (TiedGrid.occ origin) rfl hA (h6 runA rfl),
    a_run_of_hops_of_both_ways_with_every_side_open_is_in_the_class C runB (0, 0) (origin, origin)
      TwoWays.singlet (TiedGrid.occ origin) rfl hB (h6 runB rfl)⟩

/-- 7. So every family map that reads only the field gives the two one family, and D-OM fails through it on the
occupant's run sector: two states reached from the occupant by words in the class, with one family, are two
original objects. -/
theorem D_OM_fails_through_every_family_map_that_reads_only_the_field (C : NNReal) (hC : (6 : NNReal) ≤ C)
    {β : Type} (famOf : TiedGrid.St → β) (hfam : ∀ x y : TiedGrid.St, x.2 = y.2 → famOf x = famOf y) :
    ∃ yA yB : TiedGrid.St,
      (∃ w : WordFrom TiedGrid.Fr (0, 0), TiedGrid.InClass C (0, 0) (TiedGrid.occ origin) w ∧
        Executes TiedGrid.step w.2 (TiedGrid.occ origin) yA) ∧
      (∃ w : WordFrom TiedGrid.Fr (0, 0), TiedGrid.InClass C (0, 0) (TiedGrid.occ origin) w ∧
        Executes TiedGrid.step w.2 (TiedGrid.occ origin) yB) ∧
      famOf yA = famOf yB ∧
      APFB01.physicalClass (TiedGrid.InClass C (0, 0)) yA ≠ APFB01.physicalClass (TiedGrid.InClass C (0, 0)) yB := by
  obtain ⟨yA, yB, hyA, hyB, hf, hA, hB⟩ := the_two_states_after_the_runs
  obtain ⟨cA, cB⟩ := both_run_words_are_in_the_class C hC
  have h1 : (1 : NNReal) ≤ C := le_trans (by norm_num) hC
  exact ⟨yA, yB, ⟨_, cA, hyA⟩, ⟨_, cB, hyB⟩, hfam yA yB hf, the_two_states_are_two_original_objects C h1 yA yB hA hB⟩

/-- 8. The same in the one world at `gTwo`, from the occupant's state, the marks as they were. -/
theorem in_the_one_world_D_OM_fails_through_every_family_map_that_reads_only_the_grids_field (C : NNReal)
    {β : Type} (famOf : APFOne.St APFOne.gTwo → β)
    (hfam : ∀ X Y : APFOne.St APFOne.gTwo, X.1.2 = Y.1.2 → X.2 = Y.2 → famOf X = famOf Y) :
    ∃ ZA ZB : APFOne.St APFOne.gTwo,
      Executes APFOne.step (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord (0, 0) (origin, origin) runA).2)
        (APFOne.occTwo origin) ZA ∧
      Executes APFOne.step (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord (0, 0) (origin, origin) runB).2)
        (APFOne.occTwo origin) ZB ∧
      famOf ZA = famOf ZB ∧
      APFB01.physicalClass (APFOne.InClass C APFOne.gTwo) ZA ≠ APFB01.physicalClass (APFOne.InClass C APFOne.gTwo) ZB := by
  obtain ⟨yA, yB, hyA, hyB, hf, hA, hB⟩ := the_two_states_after_the_runs
  refine ⟨(yA, (APFOne.occTwo origin).2), (yB, (APFOne.occTwo origin).2), ?_, ?_, hfam _ _ hf rfl, ?_⟩
  · exact (APFOne.a_grid_word_runs_in_the_one_world_exactly_as_alone APFOne.gTwo.2 _ (APFOne.occTwo origin).2
      (APFOne.occTwo origin).1 (yA, (APFOne.occTwo origin).2)).2 ⟨hyA, rfl⟩
  · exact (APFOne.a_grid_word_runs_in_the_one_world_exactly_as_alone APFOne.gTwo.2 _ (APFOne.occTwo origin).2
      (APFOne.occTwo origin).1 (yB, (APFOne.occTwo origin).2)).2 ⟨hyB, rfl⟩
  · intro e
    have hbill : APFOne.calibration APFOne.gTwo (APFOne.resource APFOne.gTwo
        ⟨((2, 0), APFOne.gTwo.2), APFOne.liftGrid APFOne.gTwo.2 readsRecA⟩) ≤ APFOne.cap C APFOne.gTwo := by
      show (((keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag APFOne.gTwo
        (APFOne.liftGrid APFOne.gTwo.2 readsRecA)).card : ℕ) : NNReal) ≤ C + APFMark.Words.cap APFMark.Inside.twoModulators
      rw [APFOne.a_carried_grid_word_keeps_what_it_keeps_alone, Finset.card_map, the_reading_word_keeps_recA,
        Finset.card_singleton, APFOne.the_two_modulators_capacity]
      exact_mod_cast (show (1 : NNReal) ≤ C + 2 from
        le_trans (by norm_num : (1 : NNReal) ≤ 2) (le_add_of_nonneg_left (by positivity)))
    have exec : ∀ X : APFOne.St APFOne.gTwo, (∃ Z : APFOne.St ((2, 0), APFOne.gTwo.2),
        Executes APFOne.step (APFOne.liftGrid APFOne.gTwo.2 readsRecA) X Z) ↔ X.1.1 recA = true := by
      intro X
      constructor
      · rintro ⟨Z, hZ⟩
        exact (the_reading_word_executes_exactly_when_recA_is_drawn X.1).1
          ⟨Z.1, ((APFOne.a_grid_word_runs_in_the_one_world_exactly_as_alone APFOne.gTwo.2 readsRecA X.2 X.1 Z).1 hZ).1⟩
      · intro h
        obtain ⟨z, hz⟩ := (the_reading_word_executes_exactly_when_recA_is_drawn X.1).2 h
        exact ⟨(z, X.2), (APFOne.a_grid_word_runs_in_the_one_world_exactly_as_alone APFOne.gTwo.2 readsRecA X.2 X.1
          (z, X.2)).2 ⟨hz, rfl⟩⟩
    have cA : APFOne.InClass C APFOne.gTwo (yA, (APFOne.occTwo origin).2)
        ⟨((2, 0), APFOne.gTwo.2), APFOne.liftGrid APFOne.gTwo.2 readsRecA⟩ := ⟨(exec _).2 hA, hbill⟩
    have cB : ¬ APFOne.InClass C APFOne.gTwo (yB, (APFOne.occTwo origin).2)
        ⟨((2, 0), APFOne.gTwo.2), APFOne.liftGrid APFOne.gTwo.2 readsRecA⟩ := by
      rintro ⟨hx, -⟩
      have := (exec _).1 hx
      rw [show (yB, (APFOne.occTwo origin).2).1.1 recA = yB.1 recA from rfl, hB] at this
      exact Bool.false_ne_true this
    have er := congrArg (APFOccupant.OnTheOriginal.profileReading APFOne.step APFOne.resource APFOne.calibration
      (APFOne.cap C) APFOne.gTwo ⟨((2, 0), APFOne.gTwo.2), APFOne.liftGrid APFOne.gTwo.2 readsRecA⟩) e
    rw [APFOccupant.OnTheOriginal.reading_a_class, APFOccupant.OnTheOriginal.reading_a_class] at er
    exact cB ((decide_eq_decide.1 er).1 cA)

theorem a_modulators_number_has_a_first_part_one_or_minus_one (z1 z2 : APFMark.Inside.St APFMark.Inside.modulator) :
    (APFMark.Inside.numOfTwo z1 z2).r ≠ 0 := by
  show APFMark.Inside.signZ ((APFMark.Inside.readsCell z1).2 3) ≠ 0
  cases (APFMark.Inside.readsCell z1).2 3 <;> simp [APFMark.Inside.signZ]

/-- 9. At launch the occupant is in step under neither reading, at any pair of places. -/
theorem at_launch_the_occupant_is_in_step_under_neither_reading (p0 p q : V3) :
    ¬ APFOne.Agree (0, 0) p q (APFOne.occTwo p0) ∧
      ¬ APFSib.MobiusOccupant.InStep.InStepOne (0, 0) p q (APFOne.occTwo p0) := by
  have hrow : ((APFOne.occTwo p0).1.2 p q).1.r = 0 ∧ ((APFOne.occTwo p0).1.2 p q).1.x = 0 := by
    show (TwoWaysGrid.onlyAtJ p0 p0 TwoWays.singlet p q).1.r = 0 ∧ (TwoWaysGrid.onlyAtJ p0 p0 TwoWays.singlet p q).1.x = 0
    unfold TwoWaysGrid.onlyAtJ
    split_ifs <;> exact ⟨rfl, rfl⟩
  constructor
  · intro h
    apply a_modulators_number_has_a_first_part_one_or_minus_one
      (APFMark.Inside.firstOf (APFOne.occTwo p0).2) (APFMark.Inside.secondOf (APFOne.occTwo p0).2)
    rw [← congrArg Num4.r h, hrow.1]
  · intro h
    apply a_modulators_number_has_a_first_part_one_or_minus_one
      (APFMark.Inside.firstOf (APFOne.occTwo p0).2) (APFMark.Inside.secondOf (APFOne.occTwo p0).2)
    have e := congrArg Num4.r h
    rw [← e, APFSib.MobiusOccupant.Calibration.scaleNum_eq]
    simp [APFSib.MobiusOccupant.Calibration.onePlusI, hrow.1, hrow.2]

end APFOne.RunSector
