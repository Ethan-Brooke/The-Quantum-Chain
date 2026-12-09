import R2Check.R2Held

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFBridge

namespace APFSib.HeldPlace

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

end APFSib.HeldPlace

#print axioms APFSib.HeldPlace.if_the_worlds_round_is_the_knock_laid_on_every_place_and_the_occupants_own_knock_is_at_its_place_alone_then_it_is_the_step_the_bridge_lacks_and_enough_for_the_unit
#print axioms APFSib.HeldPlace.the_bridges_knock_step_is_the_knock_at_one_place_laid_on_every_place
