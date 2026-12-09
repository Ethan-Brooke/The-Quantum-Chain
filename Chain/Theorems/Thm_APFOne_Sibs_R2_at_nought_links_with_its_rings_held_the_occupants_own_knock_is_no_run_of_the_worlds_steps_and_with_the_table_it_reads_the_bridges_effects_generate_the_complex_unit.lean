/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_Sibs_R2_at_nought_links_with_its_rings_held_the_occupants_own_knock_is_no_run_of_the_worlds_steps_and_with_the_table_it_reads_the_bridges_effects_generate_the_complex_unit
title: Sib's R2, in tree form. At nought links, with its rings held, the occupant's own knock at one place is no run of
 the world's steps, and with the table its held run reads at the origin the bridge's effects generate every two by two
 complex table, i times one among them, which they do not without it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-07 22:08 Pacific: "Yes, need to get this on the tree". A
 direction; not a ruling. Sib's MSGs 228 to 231 and her four check files R2Held (96630cd8…d47b), R2Conditional
 (4072e7ae…3237), R2Derive (a9599685…3eda) and R2Occupant (0c85f69a…f946), built at this seat with her results.
 Her theorems are carried here with their proofs, in this seat's namespace, on the definitions beside this file;
 one statement is added by this seat (statement 0). The author's words that bear: 21:28, "We can prove this if
 it's not already"; 21:36, "I don't need to rule this, we can derive it"; 21:44, "The two modulator is straight out
 of Spencer brown we have it". Each a direction, not a ruling.
status: PROVED, of the definitions on file. Statement 5 is said on its hypotheses, which statement 8 then discharges
 for the field of marks with every ring held. SUPPLIED: the grid's tick at nought links, the bridge's effects and
 its knock step, the field of marks; the knock at one place and the held run are Sib's typing.
statement: in words.
 0. (this seat) knockAt is row 477's stepAt with the knock.
 1. The held run at (-1, -1, -1) leaves (1, -3, 0, 0) at the origin from e1, and (1, -1, 0, -4) from e2. So its row
    is (1 - 3i, 1 - i). Its table is hermitian, with an off-corner of real part one sixteenth.
 2. At nought links at the origin, the bridge's effects and the held table generate every table; so i times one is
    in that algebra, and it is not in the algebra of the bridge's effects alone.
 3. Control: without the knock, six ticks read (0, -4, 0, 0) and (0, 0, 0, -4), and the off-corner is nought.
 4. The bridge's knock step is the knock at one place laid on every place; the knock at (-1, -1, -1) alone is not
    it; and the held table is not in the algebra the bridge's effects generate.
 5. If the world's round is the knock laid on every place and the occupant's knock is the knock at its place alone,
    the occupant's knock is not the round, its table is the held table, and statements 2 and 4 follow.
 6. At nought links a tick commutes with every move of the grid, and so does the knock laid on every place; so does
    every word with no making; a knock at one place alone does not; so no word with no making is a knock at one place.
 7. If the occupant's knock is the knock at its place alone, it is no run of the world's steps, and it brings the unit.
 8. On the field of marks with every ring held, a knock of both modulators at one point, read, is the knock at that
    point alone; the knock at every point, read, is the bridge's knock step; so the occupant's own knock at
    (-1, -1, -1), read, is no run of the world's steps and brings the unit.
note: Beside the chain, not under it. The effects are the bridge's, which the author kept on 2 December as a check
 on the direct link from the world to the far end, not as the chain's route. Statement 6 is restated under the chain
 on the chain's own field of families in row 478, with no bridge. WHAT IT DOES NOT SHOW (Sib's MSG 230, section 5):
 that the world admits the one-place knock, or at what price; that a world on file has such an occupant; anything at
 another place, start or tick, or under the tube form; anything of the transfer. No lane. No claim that the transfer
 is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFOne_SibsR2AHeldPlaceAtNoughtLinksTheKnockAtOnePlaceSixTicksWithItBetweenTheTwoRoundsTheRowAndTableTheyReadAndAFieldMovedAlongTheGrid
import Definitions.Def_APFOne_ARunOfTicksAtNoughtLinksWithOneStepAtOnePlaceInsertedOnceAndTheWeightOfAPartAtTheOriginThatItLeaves
import Theorems.Thm_APFSib_the_bridges_effects_generate_the_complex_unit_exactly_where_some_word_tells_the_both_ones_number_from_its_turned_over_so_under_the_tube_form_at_every_place_and_at_even_links_never
import Theorems.Thm_APFOne_a_context_of_two_modulators_at_every_point_turns_with_the_grid_point_by_point_alike_everywhere_and_holds_only_one_way_on_each_heading_so_a_sum_of_ways_needs_a_family
import Theorems.Thm_APFOne_phase_3_the_field_a_step_or_reading_alike_everywhere_and_one_point_at_a_time_is_one_map_at_every_point_so_the_knock_at_every_point_and_what_a_point_reads_are_forced

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFBridge
open APFOne.FieldOfMarks (MarkField readAt knockAll Settled)

namespace APFOne.HeldPlace

/-- **0. The knock at one place is row 477's step with the knock.** -/
theorem the_knock_at_one_place_is_row_477s_step_with_the_knock (q : V3) :
    knockAt q = APFOne.OnePlaceStep.stepAt iTurn q := rfl

theorem the_held_run_from_e1 :
    heldRun ⟨-1, -1, -1⟩ (onlyAt ⟨0, 0, 0⟩ e1) ⟨0, 0, 0⟩ = ⟨1, -3, 0, 0⟩ := by decide

theorem the_held_run_from_e2 :
    heldRun ⟨-1, -1, -1⟩ (onlyAt ⟨0, 0, 0⟩ e2) ⟨0, 0, 0⟩ = ⟨1, -1, 0, -4⟩ := by decide

theorem the_held_row : heldRow = ![⟨1, -3⟩, ⟨1, -1⟩] := by
  funext k
  fin_cases k <;> simp [heldRow, the_held_run_from_e1, the_held_run_from_e2, cpart]

theorem the_held_table_is_hermitian : heldTable 1 0 = star (heldTable 0 1) := by
  simp only [heldTable, outer, star_mul', star_star]
  rw [mul_comm (star (heldRow 1)) (heldRow 0)]
  simp

theorem the_held_tables_off_corner_has_real_part_one_sixteenth : (heldTable 0 1).re = 1 / 16 := by
  simp only [heldTable, outer, the_held_row]
  simp [Complex.mul_re, Complex.mul_im]
  norm_num

/-- At nought links at the origin, the bridge's effects and the held word's table generate every table. -/
theorem at_nought_links_the_bridges_effects_and_one_held_place_generate_every_table :
    Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩) ∪ {heldTable}) = ⊤ := by
  refine APFSib.BridgeComplex.a_real_algebra_holding_the_two_corner_tables_the_ticks_table_and_a_hermitian_table_with_an_off_corner_of_real_part_not_nought_holds_every_table
    _ ?_ ?_ ?_ heldTable (Algebra.subset_adjoin (Or.inr rfl)) the_held_table_is_hermitian
    (by rw [the_held_tables_off_corner_has_real_part_one_sixteenth]; norm_num)
  · rw [← APFSib.CountEverywhere.eff_with_at noLinks ⟨0, 0, 0⟩]
    exact Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)
  · rw [← APFSib.CountEverywhere.eff_against_at noLinks ⟨0, 0, 0⟩]
    exact Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)
  · rw [← APFSib.BridgeComplex.through_any_links_the_effect_of_one_tick_along_the_first_axis_read_ahead_with_the_axis_is_one_table
      noLinks ⟨0, 0, 0⟩]
    exact Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)

/-- So with the held table the complex unit is generated, and without it it is not. -/
theorem at_nought_links_one_held_place_is_what_brings_the_complex_unit :
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩) ∪ {heldTable}) ∧
      Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉
        Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩)) := by
  refine ⟨?_, APFSib.BridgeComplex.at_nought_links_the_bridges_effects_do_not_generate_the_complex_unit _⟩
  rw [at_nought_links_the_bridges_effects_and_one_held_place_generate_every_table]
  exact Algebra.mem_top

/-- Without the knock, the same six ticks read the row nought-free and the off-corner is nought. -/
theorem without_the_held_place_the_six_ticks_off_corner_is_nought :
    runThrough noLinks (threeTicks ++ threeTicks) (onlyAt ⟨0, 0, 0⟩ e1) ⟨0, 0, 0⟩ = ⟨0, -4, 0, 0⟩ ∧
      runThrough noLinks (threeTicks ++ threeTicks) (onlyAt ⟨0, 0, 0⟩ e2) ⟨0, 0, 0⟩ = ⟨0, 0, 0, -4⟩ := by
  constructor <;> decide

/-- 1. The bridge's own knock step is the knock at one place, laid on every place. -/
theorem the_bridges_knock_step_is_the_knock_at_one_place_laid_on_every_place
    (L : APFOne.Quarter.LinksQ) (ψ : V3 → Num4) :
    runThrough L [.knock] ψ = fun p => knockAt p ψ p := by
  funext p
  simp [runThrough, knockAt]

/-- 2. The knock at one place alone is not the knock laid on every place. -/
theorem the_knock_at_one_place_alone_is_not_the_knock_laid_on_every_place :
    knockAt ⟨-1, -1, -1⟩ ≠ runThrough noLinks [.knock] := by
  intro h
  have h1 := congrFun (congrFun h (onlyAt ⟨0, 0, 0⟩ e1)) ⟨0, 0, 0⟩
  revert h1
  decide

/-- 3. At nought links, the held word's table is not in the algebra the bridge's effects generate:
every table there has an off-corner of real part nought, and the held table's is one sixteenth. -/
theorem at_nought_links_the_held_table_is_not_in_the_algebra_the_bridges_effects_generate :
    heldTable ∉ Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩)) := by
  intro h
  have h0 := (APFSib.BridgeComplex.where_every_effect_has_an_off_corner_of_real_part_nought_every_table_the_bridges_effects_generate_has_real_corners_and_such_off_corners
    noLinks ⟨0, 0, 0⟩ (APFSib.EvenLinks.effOf_off_corner noLinks (fun _ _ => Or.inl rfl) ⟨0, 0, 0⟩) _ h).2.2.1
  rw [the_held_tables_off_corner_has_real_part_one_sixteenth] at h0
  norm_num at h0

/-- 4. The conditional. Suppose the world's round acts at each place as the bridge's knock step, the knock laid
on every place, and the occupant's own knock is the knock at its place alone. Then the occupant's knock is not
the world's step; the table it reads is outside what the bridge's effects generate; with it the bridge's effects
generate every table; so i times one is generated with it and not without it. At nought links, at the origin,
with the occupant at (-1, -1, -1). -/
theorem if_the_worlds_round_is_the_knock_laid_on_every_place_and_the_occupants_own_knock_is_at_its_place_alone_then_it_is_the_step_the_bridge_lacks_and_enough_for_the_unit
    (round occupant : (V3 → Num4) → V3 → Num4)
    (hround : round = runThrough noLinks [.knock])
    (hocc : occupant = knockAt ⟨-1, -1, -1⟩) :
    occupant ≠ round ∧
    (fun i j => (((1 : ℝ) / (2 : ℝ) ^ 6 : ℝ) : ℂ) * outer
        ![cpart true (runThrough noLinks threeTicks (occupant (runThrough noLinks threeTicks
            (onlyAt ⟨0, 0, 0⟩ e1))) ⟨0, 0, 0⟩),
          cpart true (runThrough noLinks threeTicks (occupant (runThrough noLinks threeTicks
            (onlyAt ⟨0, 0, 0⟩ e2))) ⟨0, 0, 0⟩)] i j : Matrix (Fin 2) (Fin 2) ℂ) = heldTable ∧
    heldTable ∉ Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩)) ∧
    Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩) ∪ {heldTable}) = ⊤ ∧
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩) ∪ {heldTable}) ∧
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩)) := by
  subst hround hocc
  exact ⟨the_knock_at_one_place_alone_is_not_the_knock_laid_on_every_place, rfl,
    at_nought_links_the_held_table_is_not_in_the_algebra_the_bridges_effects_generate,
    at_nought_links_the_bridges_effects_and_one_held_place_generate_every_table,
    at_nought_links_one_held_place_is_what_brings_the_complex_unit.1,
    at_nought_links_one_held_place_is_what_brings_the_complex_unit.2⟩

theorem ahead_shift (k : Fin 3) (d p : V3) :
    ahead k ⟨p.x - d.x, p.y - d.y, p.z - d.z⟩ =
      (⟨(ahead k p).x - d.x, (ahead k p).y - d.y, (ahead k p).z - d.z⟩ : V3) := by
  fin_cases k <;> simp [ahead] <;> ring

theorem behind_shift (k : Fin 3) (d p : V3) :
    behind k ⟨p.x - d.x, p.y - d.y, p.z - d.z⟩ =
      (⟨(behind k p).x - d.x, (behind k p).y - d.y, (behind k p).z - d.z⟩ : V3) := by
  fin_cases k <;> simp [behind] <;> ring

/-- 1. At nought links a tick along any axis treats every place alike: it commutes with every move of the grid. -/
theorem at_nought_links_a_tick_commutes_with_every_move_of_the_grid (k : Fin 3) (d : V3) (ψ : V3 → Num4) :
    tickThrough k (fun _ => 0) (shiftBy d ψ) = shiftBy d (tickThrough k (fun _ => 0) ψ) := by
  funext p
  simp only [tickThrough, shiftBy, ahead_shift, behind_shift]

/-- 2. So does the bridge's knock, laid on every place. -/
theorem the_knock_laid_on_every_place_commutes_with_every_move_of_the_grid (d : V3) (ψ : V3 → Num4) :
    runThrough noLinks [.knock] (shiftBy d ψ) = shiftBy d (runThrough noLinks [.knock] ψ) := by
  funext p
  simp [runThrough, shiftBy]

/-- 3. So every word of the world's own steps, the ticks and the knock with no making, treats every place alike. -/
theorem at_nought_links_every_word_with_no_making_commutes_with_every_move_of_the_grid
    (l : List OneStep) (hl : NoMake l) (d : V3) (ψ : V3 → Num4) :
    runThrough noLinks l (shiftBy d ψ) = shiftBy d (runThrough noLinks l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons st l ih =>
    have hl' : NoMake l := fun s hs => hl s (List.mem_cons_of_mem _ hs)
    cases st with
    | tick k =>
      simp only [runThrough]
      rw [show noLinks k = (fun _ => 0) from rfl, at_nought_links_a_tick_commutes_with_every_move_of_the_grid]
      exact ih hl' _
    | make q s => exact absurd rfl (hl _ List.mem_cons_self q s)
    | knock =>
      simp only [runThrough]
      have h2 := the_knock_laid_on_every_place_commutes_with_every_move_of_the_grid d ψ
      simp only [runThrough] at h2
      rw [h2]
      exact ih hl' _

theorem iTurn_zero : iTurn ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by decide

theorem iTurn_e1_ne : iTurn e1 ≠ e1 := by decide

/-- 4. A knock at one place alone does not treat every place alike. -/
theorem a_knock_at_one_place_alone_does_not_commute_with_a_move_of_the_grid (q : V3) :
    knockAt q (shiftBy ⟨1, 0, 0⟩ (onlyAt q e1)) ≠ shiftBy ⟨1, 0, 0⟩ (knockAt q (onlyAt q e1)) := by
  intro h
  have h1 := congrFun h ⟨q.x + 1, q.y, q.z⟩
  have hne : (⟨q.x + 1, q.y, q.z⟩ : V3) ≠ q := by
    intro he; have := congrArg V3.x he; simp at this
  have hq : (⟨q.x + 1 - 1, q.y - 0, q.z - 0⟩ : V3) = q := by ext <;> simp
  simp only [knockAt, shiftBy, if_neg hne, hq, onlyAt, if_true] at h1
  exact iTurn_e1_ne h1.symm

/-- 5. So at nought links no word of the world's own steps is a knock at one place alone: the occupant's knock,
if it is at its place alone, is not the world's round nor any run of the world's steps. -/
theorem at_nought_links_no_word_with_no_making_is_a_knock_at_one_place_alone
    (l : List OneStep) (hl : NoMake l) (q : V3) :
    runThrough noLinks l ≠ knockAt q := by
  intro h
  apply a_knock_at_one_place_alone_does_not_commute_with_a_move_of_the_grid q
  rw [← h]
  exact at_nought_links_every_word_with_no_making_commutes_with_every_move_of_the_grid l hl _ _

/-- 6. The conditional with one hypothesis left: if the occupant's own knock is the knock at its place alone,
then it is no run of the world's steps, the table it reads is outside what the bridge's effects generate, and
with it they generate i times one, which they do not without it. -/
theorem if_the_occupants_own_knock_is_at_its_place_alone_it_is_no_run_of_the_worlds_steps_and_it_brings_the_unit
    (occupant : (V3 → Num4) → V3 → Num4) (hocc : occupant = knockAt ⟨-1, -1, -1⟩) :
    (∀ l : List OneStep, NoMake l → runThrough noLinks l ≠ occupant) ∧
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩) ∪ {heldTable}) ∧
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩)) := by
  subst hocc
  exact ⟨fun l hl => at_nought_links_no_word_with_no_making_is_a_knock_at_one_place_alone l hl _,
    at_nought_links_one_held_place_is_what_brings_the_complex_unit.1,
    at_nought_links_one_held_place_is_what_brings_the_complex_unit.2⟩

/-- 1. On the tree's field of marks (row 371), with every ring held, a knock of both modulators at one point,
read, is the knock at that point alone. From row 372, statement 3. -/
theorem with_every_ring_held_the_knock_of_a_points_own_modulators_read_is_the_knock_at_that_point_alone
    (m : MarkField) (hm : Settled m) (q : V3) :
    readAt (APFOne.FieldOfMarks.knockAt q m) = knockAt q (readAt m) := by
  funext p
  obtain ⟨h1, h2⟩ :=
    APFOne.FieldOfMarks.with_every_ring_settled_a_knock_at_one_point_turns_the_number_there_and_no_other m hm q
  by_cases hp : p = q
  · subst hp
    rw [h1]
    simp [knockAt, iTurn]
  · rw [h2 p hp]
    simp [knockAt, hp]

/-- 2. With every ring held, a knock of both modulators at every point, read, is the bridge's knock step. -/
theorem with_every_ring_held_the_knock_at_every_point_read_is_the_bridges_knock_step
    (m : MarkField) (hm : Settled m) :
    readAt (knockAll m) = runThrough noLinks [.knock] (readAt m) := by
  funext p
  simp only [readAt, knockAll, runThrough]
  exact APFMark.Wired.with_the_rings_settled_a_knock_of_both_modulators_is_the_turn_in_place_by_the_unit
    _ _ (hm p).1 (hm p).2

/-- 3. So, on the field of marks with every ring held: the occupant's own knock at (-1, -1, -1), read, is no run
of the world's steps, and the bridge's effects generate i times one with the table it reads and not without it. -/
theorem with_every_ring_held_the_occupants_own_knock_is_no_run_of_the_worlds_steps_and_it_brings_the_unit
    (m : MarkField) (hm : Settled m) :
    readAt (APFOne.FieldOfMarks.knockAt ⟨-1, -1, -1⟩ m) = knockAt ⟨-1, -1, -1⟩ (readAt m) ∧
    (∀ l : List OneStep, NoMake l → runThrough noLinks l ≠ knockAt ⟨-1, -1, -1⟩) ∧
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩) ∪ {heldTable}) ∧
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ Algebra.adjoin ℝ (Set.range (effOf noLinks ⟨0, 0, 0⟩)) :=
  ⟨with_every_ring_held_the_knock_of_a_points_own_modulators_read_is_the_knock_at_that_point_alone m hm _,
    (if_the_occupants_own_knock_is_at_its_place_alone_it_is_no_run_of_the_worlds_steps_and_it_brings_the_unit
      _ rfl)⟩

end APFOne.HeldPlace
