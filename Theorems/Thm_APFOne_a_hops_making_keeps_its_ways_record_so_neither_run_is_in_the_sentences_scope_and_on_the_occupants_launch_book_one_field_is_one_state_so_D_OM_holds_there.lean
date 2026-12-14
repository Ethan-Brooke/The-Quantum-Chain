/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 743; research, record 196)
name: APFOne_a_hops_making_keeps_its_ways_record_so_neither_run_is_in_the_sentences_scope_and_on_the_occupants_launch_book_one_field_is_one_state_so_D_OM_holds_there
title: A hop's making keeps its way's record, so neither run is in the sentence's scope; and on the occupant's launch
 book one field is one state, so D-OM holds there
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 15:04 Pacific: "Yes hold for now - let's return to the work" (record
 156's exit (ii), derived, not ruled: the author's 14:27 "need to derive ii"). Auditor 173 (14:48): rows 1602 and
 1603 pass; for the counted ends, every eligible pair must agree, across record sets when both qualify; step 1, check
 whether runs A and B both satisfy the actual no-member-record guard, and if only one or neither does, prove the
 exclusion and generalize it to the remaining pairs. Used: row 1595 (the hop words); rows 1600 and 1603 (no word
 erases a record; a word keeps drawn what it keeps; what is drawn was drawn or kept; the two runs); row 538,
 statement 6 (the end at one tally from raw possibilities to families on a sector, B01's premise proved); the one
 world's carrying of a grid word (APFOne).
status: PROVED for the worlds as supplied; research row under record 196. No claim beyond the statement.
statement: (1) Ticks keep no record; from any state they run, and leave the records as they were and the field
 fieldAfter. (2) The occupant keeps no way's record. (3) A run of hops with at least one hop, from any state, leaves
 drawn the record its own first making keeps, a way's record. (4) So after runA and after runB from the occupant a
 way's record is drawn, the same one (their first hops agree); neither state has the occupant's records, at any
 context. (5) From the occupant, the records a word leaves are the occupant's own exactly when the records the word
 keeps are among the occupant's one record. (6) The tick sector lies in the launch-book sector, and there no way's
 record is kept. (7) On the launch-book sector, one field is one state. (8) So D-OM holds on the launch-book sector
 through any family map whose oriented multiplicity gives back the field there; and (9) row 538's end at one tally
 holds there, as a theorem, B01's premise proved. (10) In the one world at gTwo, the grid's ticks carried beside the
 marks leave the occupant's records and the marks as they were, and on that sector one grid field is one state; (11)
 the end at one tally holds there in the same way.
note: What it answers. Auditor 173's step 1. Each making keeps its way's record and gains only at its place (row
 1595; madeFirstF, madeSecondF): a run of hops is a path recorded hop by hop, not a sum of paths. Under the installed
 sentence's own condition, a family that keeps no record of its members, read with the run family of rows 1545 to
 1548 and 1598 (the members are the runs; a record of a member is a record its own word keeps), neither run A nor run
 B qualifies: each keeps the record of its own first making (4). So row 1603's pair lies outside the ends' scope.
 Generalized (5): from the occupant, a state keeps no record beyond the occupant's exactly when its word keeps none;
 on those states one field is one state (7), so the Auditor's comparison across record sets is empty there.
 WHAT IT DOES NOT SHOW. That reading of the guard is not in the tree (row 562 leaves the guard undefined); it is
 offered for the Auditor's classification. Condition 1 (a family map whose oriented multiplicity gives back the
 field) is a hypothesis in (8) to (11); it rests on record 197. States reached by makings of the pair's mark at other
 places or contexts, or by words of the marks, are not covered. The grid's end (Auditor 173, step 2) is not
 touched. Call 7 is not moved. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheTicksOfTheTiedGridAsAWordTheFieldTheyLeaveAStateThatKeepsAWaysRecordAndTheOccupantsLaunchBookAndTickSectors
import Theorems.Thm_APFOne_on_the_occupants_run_sector_condition_two_fails_two_runs_leave_one_field_and_two_original_objects_and_at_launch_the_occupant_is_in_step_under_neither_reading

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFOne.TiedHops APFOccupant.AnyRings APFOriented

namespace APFOne.TickSector

/-- 1a. Ticks keep no record. -/
theorem the_ticks_keep_no_record (g0 c : TiedGrid.Ctx) (ws : List Bool) :
    keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 (ticksWord c ws).2 = ∅ := by
  induction ws generalizing c with
  | nil => rfl
  | cons w ws ih =>
    show TiedGrid.kf (tickOf w c) ∪
      keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 (ticksWord (nextCtx w c) ws).2 = ∅
    rw [ih (nextCtx w c)]
    cases w <;> rfl

/-- 1b. From any state the ticks run, and leave the records as they were and the field `fieldAfter`. -/
theorem the_ticks_run_and_leave_the_records (c : TiedGrid.Ctx) (ws : List Bool) :
    ∀ x y : TiedGrid.St, Executes TiedGrid.step (ticksWord c ws).2 x y ↔ y = (x.1, fieldAfter c ws x.2) := by
  induction ws generalizing c with
  | nil =>
    intro x y
    show x = y ↔ y = (x.1, x.2)
    constructor
    · rintro rfl; rfl
    · rintro rfl; rfl
  | cons w ws ih =>
    intro x y
    have hact : TiedGrid.act (tickOf w c) x = (x.1, tickOne w c x.2) := by cases w <;> rfl
    have hrun : TiedGrid.runs (tickOf w c) x := by cases w <;> exact trivial
    show (∃ z, (TiedGrid.runs (tickOf w c) x ∧ z = TiedGrid.act (tickOf w c) x) ∧
        Executes TiedGrid.step (ticksWord (nextCtx w c) ws).2 z y) ↔
      y = (x.1, fieldAfter (nextCtx w c) ws (tickOne w c x.2))
    rw [hact]
    constructor
    · rintro ⟨z, ⟨-, rfl⟩, h⟩
      exact (ih (nextCtx w c) _ y).1 h
    · intro h
      exact ⟨_, ⟨hrun, rfl⟩, (ih (nextCtx w c) _ y).2 h⟩

/-- 2. The occupant keeps no way's record: its one record is the pair's. -/
theorem the_occupant_keeps_no_ways_record (p0 : V3) : ¬ KeepsAWaysRecord (TiedGrid.occ p0) := by
  rintro ⟨w, c, p, s, h⟩
  have h' : decide (TiedGrid.wayRec w c p s = TiedGrid.pairRec (0, 0) p0 false) = true := h
  simp [TiedGrid.wayRec, TiedGrid.pairRec] at h'

/-- 3. A run with at least one hop, from any state, leaves drawn the record its own first making keeps. -/
theorem a_run_with_a_hop_keeps_drawn_the_record_of_its_first_making (c : TiedGrid.Ctx) (o : V3 × V3)
    (h : Bool × Bool) (r : List (Bool × Bool)) (x y : TiedGrid.St)
    (hx : Executes TiedGrid.step (jointRunWord c o (h :: r)).2 x y) :
    y.1 (TiedGrid.wayRec h.1 (nextCtx h.1 c) (placeOf h.1 (movePair h.1 (axisAfter h.1 c) h.2 o)) h.2) = true := by
  apply APFOne.RunSector.after_a_word_every_record_it_keeps_is_drawn c _ x y hx
  show _ ∈ TiedGrid.kf (tickOf h.1 c) ∪ (TiedGrid.kf (TiedGrid.Fr.mk (nextCtx h.1 c) h.1
      (placeOf h.1 (movePair h.1 (axisAfter h.1 c) h.2 o)) h.2) ∪
    keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag c
      (jointRunWord (nextCtx h.1 c) (movePair h.1 (axisAfter h.1 c) h.2 o) r).2)
  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))

/-- 3'. So after a run with at least one hop a way's record is kept. -/
theorem after_a_run_with_a_hop_a_ways_record_is_kept (c : TiedGrid.Ctx) (o : V3 × V3)
    (h : Bool × Bool) (r : List (Bool × Bool)) (x y : TiedGrid.St)
    (hx : Executes TiedGrid.step (jointRunWord c o (h :: r)).2 x y) : KeepsAWaysRecord y :=
  ⟨_, _, _, _, a_run_with_a_hop_keeps_drawn_the_record_of_its_first_making c o h r x y hx⟩

/-- 4. After runA and after runB from the occupant, the record of the first making is drawn (the two first hops
agree), so a way's record is kept; neither state has the occupant's records, at any context. -/
theorem each_run_keeps_the_record_of_its_own_first_making :
    ∃ yA yB : TiedGrid.St,
      Executes TiedGrid.step (jointRunWord (0, 0) (APFOne.RunSector.origin, APFOne.RunSector.origin)
        APFOne.RunSector.runA).2 (TiedGrid.occ APFOne.RunSector.origin) yA ∧
      Executes TiedGrid.step (jointRunWord (0, 0) (APFOne.RunSector.origin, APFOne.RunSector.origin)
        APFOne.RunSector.runB).2 (TiedGrid.occ APFOne.RunSector.origin) yB ∧
      yA.2 = yB.2 ∧ yA.1 APFOne.RunSector.recA = true ∧ yB.1 APFOne.RunSector.recA = false ∧
      KeepsAWaysRecord yA ∧ KeepsAWaysRecord yB ∧
      (∀ g, ¬ OnLaunchBook APFOne.RunSector.origin g yA) ∧ (∀ g, ¬ OnLaunchBook APFOne.RunSector.origin g yB) := by
  obtain ⟨yA, yB, hA, hB, hf, hrA, hrB⟩ := APFOne.RunSector.the_two_states_after_the_runs
  have kA : KeepsAWaysRecord yA :=
    after_a_run_with_a_hop_a_ways_record_is_kept (0, 0) _ (true, true) APFOne.RunSector.runA.tail _ yA hA
  have kB : KeepsAWaysRecord yB :=
    after_a_run_with_a_hop_a_ways_record_is_kept (0, 0) _ (true, true) APFOne.RunSector.runB.tail _ yB hB
  have off : ∀ y, KeepsAWaysRecord y → ∀ g, ¬ OnLaunchBook APFOne.RunSector.origin g y := by
    rintro y ⟨w, c, p, s, hy⟩ g ⟨-, hb⟩
    rw [hb] at hy
    exact the_occupant_keeps_no_ways_record _ ⟨w, c, p, s, hy⟩
  exact ⟨yA, yB, hA, hB, hf, hrA, hrB, kA, kB, off yA kA, off yB kB⟩

/-- 5. From the occupant, the records a word leaves are the occupant's own exactly when the records the word keeps
are among the occupant's one record. -/
theorem from_the_occupant_the_records_stay_its_own_exactly_when_the_word_keeps_only_its_record (p0 : V3)
    {g : TiedGrid.Ctx} (W : Word TiedGrid.Fr (0, 0) g) (y : TiedGrid.St)
    (hx : Executes TiedGrid.step W (TiedGrid.occ p0) y) :
    y.1 = (TiedGrid.occ p0).1 ↔
      keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag (0, 0) W ⊆ {TiedGrid.pairRec (0, 0) p0 false} := by
  have occ_iff : ∀ r, (TiedGrid.occ p0).1 r = true ↔ r = TiedGrid.pairRec (0, 0) p0 false := fun r => by
    show decide (r = TiedGrid.pairRec (0, 0) p0 false) = true ↔ _
    exact decide_eq_true_iff
  constructor
  · intro e r hr
    have h1 := APFOne.RunSector.after_a_word_every_record_it_keeps_is_drawn (0, 0) W _ y hx r hr
    rw [e] at h1
    exact Finset.mem_singleton.mpr ((occ_iff r).1 h1)
  · intro hk
    funext r
    by_cases hy : y.1 r = true
    · rcases APFOne.RunSector.after_a_word_a_drawn_record_was_drawn_or_kept (0, 0) W _ y hx r hy with h0 | h0
      · rw [hy, h0]
      · rw [hy, (occ_iff r).2 (Finset.mem_singleton.mp (hk h0))]
    · have hy' : y.1 r = false := by simpa using hy
      have ho : (TiedGrid.occ p0).1 r = false := by
        cases ho' : (TiedGrid.occ p0).1 r with
        | false => rfl
        | true =>
          exact absurd (APFOne.TiedHops.no_word_of_the_tied_grid_erases_a_record W _ y hx r ho') hy
      rw [hy', ho]

/-- 6. The tick sector lies in the launch-book sector, and there no way's record is kept. -/
theorem the_tick_sector_lies_on_the_launch_book (p0 : V3) (g : TiedGrid.Ctx) (y : TiedGrid.St)
    (h : OnTickSector p0 g y) : OnLaunchBook p0 g y := by
  obtain ⟨ws, hg, hx⟩ := h
  refine ⟨⟨ticksWord (0, 0) ws, hg, hx⟩, ?_⟩
  rw [(the_ticks_run_and_leave_the_records (0, 0) ws _ y).1 hx]

theorem on_the_launch_book_no_ways_record_is_kept (p0 : V3) (g : TiedGrid.Ctx) (y : TiedGrid.St)
    (h : OnLaunchBook p0 g y) : ¬ KeepsAWaysRecord y := by
  rintro ⟨w, c, p, s, hy⟩
  rw [h.2] at hy
  exact the_occupant_keeps_no_ways_record p0 ⟨w, c, p, s, hy⟩

/-- 7. On the launch-book sector, one field is one state. -/
theorem on_the_launch_book_one_field_is_one_state (p0 : V3) (g : TiedGrid.Ctx) (y y' : TiedGrid.St)
    (h : OnLaunchBook p0 g y) (h' : OnLaunchBook p0 g y') (e : y.2 = y'.2) : y = y' :=
  Prod.ext (h.2.trans h'.2.symm) e

/-- 8. D-OM on the launch-book sector, through any family map whose oriented multiplicity gives back the field
there. -/
theorem D_OM_on_the_launch_book {n : ℕ} (C : NNReal) (p0 : V3) (g : TiedGrid.Ctx) (famOf : TiedGrid.St → FamilyN n)
    (hfam : ∀ y y', OnLaunchBook p0 g y → OnLaunchBook p0 g y' →
      omult oppN (tallyN (famOf y)) = omult oppN (tallyN (famOf y')) → y.2 = y'.2) :
    ∀ y y', OnLaunchBook p0 g y → OnLaunchBook p0 g y' →
      omult oppN (tallyN (famOf y)) = omult oppN (tallyN (famOf y')) →
        ∀ w : WordFrom TiedGrid.Fr g, TiedGrid.calibration g (TiedGrid.resource g w) ≤ TiedGrid.cap C g →
          ((∃ z, Executes TiedGrid.step w.2 y z) ↔ (∃ z, Executes TiedGrid.step w.2 y' z)) := by
  intro y y' hy hy' e w _
  rw [on_the_launch_book_one_field_is_one_state p0 g y y' hy hy' (hfam y y' hy hy' e)]

/-- 9. Row 538's end at one tally on the launch-book sector, as a theorem: two states there whose families have one
tally are one original object. -/
theorem on_the_launch_book_states_whose_families_have_one_tally_are_one_original_object {n : ℕ} (C : NNReal)
    (p0 : V3) (g : TiedGrid.Ctx) (famOf : TiedGrid.St → FamilyN n)
    (hfam : ∀ y y', OnLaunchBook p0 g y → OnLaunchBook p0 g y' →
      omult oppN (tallyN (famOf y)) = omult oppN (tallyN (famOf y')) → y.2 = y'.2)
    (y y' : TiedGrid.St) (hy : OnLaunchBook p0 g y) (hy' : OnLaunchBook p0 g y')
    (h : tallyN (famOf y) = tallyN (famOf y')) :
    APFB01.physicalClass (Cont TiedGrid.step TiedGrid.resource TiedGrid.calibration (TiedGrid.cap C) g) y =
      APFB01.physicalClass (Cont TiedGrid.step TiedGrid.resource TiedGrid.calibration (TiedGrid.cap C) g) y' :=
  APFOccupant.OnTheOriginal.raw_possibilities_whose_families_have_one_tally_are_one_object TiedGrid.step
    TiedGrid.resource TiedGrid.calibration (TiedGrid.cap C) g (OnLaunchBook p0 g) famOf
    (D_OM_on_the_launch_book C p0 g famOf hfam) y y' hy hy' h

/-- 10a. In the one world at `gTwo`, the grid's ticks carried beside the marks leave the occupant's records and the
marks as they were. -/
theorem in_the_one_world_the_grids_ticks_leave_the_records_and_the_marks (p0 : V3) (ws : List Bool)
    (Z : APFOne.St ((ticksWord (0, 0) ws).1, APFOne.gTwo.2)) :
    Executes APFOne.step (APFOne.liftGrid APFOne.gTwo.2 (ticksWord (0, 0) ws).2) (APFOne.occTwo p0) Z ↔
      Z = (((TiedGrid.occ p0).1, fieldAfter (0, 0) ws (TiedGrid.occ p0).2), (APFOne.occTwo p0).2) := by
  rw [APFOne.a_grid_word_runs_in_the_one_world_exactly_as_alone APFOne.gTwo.2 _ (APFOne.occTwo p0).2
    (APFOne.occTwo p0).1 Z, the_ticks_run_and_leave_the_records]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 h2
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- 10b. On that sector, one grid field is one state. -/
theorem on_the_one_worlds_tick_sector_one_field_is_one_state (p0 : V3) (gc : TiedGrid.Ctx)
    (Z Z' : APFOne.St (gc, APFOne.gTwo.2)) (h : OnTickSectorTwo p0 gc Z) (h' : OnTickSectorTwo p0 gc Z')
    (e : Z.1.2 = Z'.1.2) : Z = Z' := by
  obtain ⟨ws, -, hx⟩ := h
  obtain ⟨ws', -, hx'⟩ := h'
  have k := (in_the_one_world_the_grids_ticks_leave_the_records_and_the_marks p0 ws Z).1 hx
  have k' := (in_the_one_world_the_grids_ticks_leave_the_records_and_the_marks p0 ws' Z').1 hx'
  have b1 : Z.1.1 = Z'.1.1 := by rw [k, k']
  have b2 : Z.2 = Z'.2 := by rw [k, k']
  exact Prod.ext (Prod.ext b1 e) b2

/-- 11. Row 538's end at one tally on the one world's tick sector, as a theorem. -/
theorem on_the_one_worlds_tick_sector_states_whose_families_have_one_tally_are_one_original_object {n : ℕ}
    (C : NNReal) (p0 : V3) (gc : TiedGrid.Ctx) (famOf : APFOne.St (gc, APFOne.gTwo.2) → FamilyN n)
    (hfam : ∀ Z Z', OnTickSectorTwo p0 gc Z → OnTickSectorTwo p0 gc Z' →
      omult oppN (tallyN (famOf Z)) = omult oppN (tallyN (famOf Z')) → Z.1.2 = Z'.1.2)
    (Z Z' : APFOne.St (gc, APFOne.gTwo.2)) (hZ : OnTickSectorTwo p0 gc Z) (hZ' : OnTickSectorTwo p0 gc Z')
    (h : tallyN (famOf Z) = tallyN (famOf Z')) :
    APFB01.physicalClass (Cont APFOne.step APFOne.resource APFOne.calibration (APFOne.cap C) (gc, APFOne.gTwo.2)) Z =
      APFB01.physicalClass (Cont APFOne.step APFOne.resource APFOne.calibration (APFOne.cap C) (gc, APFOne.gTwo.2)) Z' :=
  APFOccupant.OnTheOriginal.raw_possibilities_whose_families_have_one_tally_are_one_object APFOne.step
    APFOne.resource APFOne.calibration (APFOne.cap C) (gc, APFOne.gTwo.2) (OnTickSectorTwo p0 gc) famOf
    (fun Z Z' hZ hZ' e w _ => by
      rw [on_the_one_worlds_tick_sector_one_field_is_one_state p0 gc Z Z' hZ hZ' (hfam Z Z' hZ hZ' e)])
    Z Z' hZ hZ' h

end APFOne.TickSector
