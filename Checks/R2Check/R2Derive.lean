import R2Check.R2Held

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFBridge

namespace APFSib.HeldPlace

/-- The field moved along the grid by `d`. -/
def shiftBy (d : V3) (ψ : V3 → Num4) : V3 → Num4 := fun p => ψ ⟨p.x - d.x, p.y - d.y, p.z - d.z⟩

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

end APFSib.HeldPlace

#print axioms APFSib.HeldPlace.if_the_occupants_own_knock_is_at_its_place_alone_it_is_no_run_of_the_worlds_steps_and_it_brings_the_unit
#print axioms APFSib.HeldPlace.at_nought_links_no_word_with_no_making_is_a_knock_at_one_place_alone
