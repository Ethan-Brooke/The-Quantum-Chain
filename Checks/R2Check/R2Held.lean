import Theorems.Thm_APFSib_the_bridges_effects_generate_the_complex_unit_exactly_where_some_word_tells_the_both_ones_number_from_its_turned_over_so_under_the_tube_form_at_every_place_and_at_even_links_never

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFBridge

namespace APFSib.HeldPlace

/-- A knock at one place only. -/
def knockAt (q : V3) (ψ : V3 → Num4) : V3 → Num4 := fun p => if p = q then iTurn (ψ p) else ψ p

/-- Three ticks, one round of the axes. -/
def threeTicks : List OneStep := [.tick 1, .tick 2, .tick 0]

/-- Nought links. -/
def noLinks : APFOne.Quarter.LinksQ := fun _ _ => 0

/-- Six ticks at nought links, with the place q knocked alone between the two rounds. -/
def heldRun (q : V3) (ψ : V3 → Num4) : V3 → Num4 :=
  runThrough noLinks threeTicks (knockAt q (runThrough noLinks threeTicks ψ))

/-- The row the held word reads at the origin on the side with the axis, from e1 and e2 held at the origin. -/
def heldRow : Fin 2 → ℂ :=
  ![cpart true (heldRun ⟨-1, -1, -1⟩ (onlyAt ⟨0, 0, 0⟩ e1) ⟨0, 0, 0⟩),
    cpart true (heldRun ⟨-1, -1, -1⟩ (onlyAt ⟨0, 0, 0⟩ e2) ⟨0, 0, 0⟩)]

/-- The held word's table, scaled as the bridge scales six ticks. -/
noncomputable def heldTable : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  (((1 : ℝ) / (2 : ℝ) ^ 6 : ℝ) : ℂ) * outer heldRow i j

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

end APFSib.HeldPlace

#print axioms APFSib.HeldPlace.at_nought_links_one_held_place_is_what_brings_the_complex_unit
#print axioms APFSib.HeldPlace.without_the_held_place_the_six_ticks_off_corner_is_nought
