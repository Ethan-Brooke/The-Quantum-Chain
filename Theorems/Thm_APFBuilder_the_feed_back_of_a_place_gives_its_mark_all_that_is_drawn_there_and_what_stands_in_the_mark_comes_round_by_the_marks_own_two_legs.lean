/-
name: APFBuilder_the_feed_back_of_a_place_gives_its_mark_all_that_is_drawn_there_and_what_stands_in_the_mark_comes_round_by_the_marks_own_two_legs
title: The feed-back of a place gives its mark all that is drawn there, and what stands in the mark comes round by the mark's own two legs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/602, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. In the world of marks with anything inside: whatever is drawn at a place beside its re-entering mark is met again by the
    mark at every step. After n steps the cell inside reads the form of b beside the mark, n deep.
 2. So from the first step on it reads the mark with b in it, and b beside. A context that meets the condition is given.
 3. With crossings counted, the re-entering mark's two legs are one quarter turn, for its own sides and for what is set in it.
 4. So in Sib's `inside` what has crossed comes round by one knock, as the mark does.
 5. If the mark and what stands in it go round alike, either way, the two hold the product; if opposite ways, the opposite
    pairing; by the calculus's plain crossing, nothing after a round.
 6. The feed-back alone, counted, leaves nothing of the second after a round. What makes the pair is that the first's mark,
    drawn or not at that moment, turns the second over.
note: The world and its feed-back are the builder's draft typings of November, met by the declared forms. What is drawn at the place there is an expression, not an occupant's held ring; that a second occupant is so drawn, that its mark turns the second over at each moment, and that crossings are counted, stay readings. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_AFormsStepWithItsCrossingsCountedAndAMarkAndWhatStandsInItEachGoingRoundItsOwnWay
import Theorems.Thm_APFSib_beside_the_mark_and_in_the_mark_are_one_form_where_the_whole_space_re_enters_the_mark_and_at_each_of_four_ways_of_standing_a_turn_of_either_is_a_turn_of_it
import Definitions.Def_APFSib_BInTheMarkBBesideTheMarkAndTheFourWaysOfStandingAtTheFirstsMarks

set_option autoImplicit false

namespace Builder.AtThePlace602

section place

open LawsOfForm APFMark.Inside APFSib.OneSide

theorem read_alike (x : ℕ) {ρ σ : ℕ → Bool} (h : ∀ y, y ≠ x → ρ y = σ y) : ∀ e : Expr, Without x e → eval ρ e = eval σ e
  | .blank, _ => rfl
  | .var y, w => h y w
  | .cross a, w => congrArg (fun b => !b) (read_alike x h a w)
  | .beside a b, w => by
      change (eval ρ a || eval ρ b) = (eval σ a || eval σ b)
      rw [read_alike x h a w.1, read_alike x h b w.2]

variable (g : Ctx) (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))

/-- The feed-back leaves every cell but its own reading as it did. -/
theorem every_other_cell_reads_the_same (z : St g) (y : ℕ) (hy : y ≠ g.dims.1 + 1 + j.val) :
    cellReads g.dims (runWire g.dims (feedBack g i j) z) y = cellReads g.dims z y := by
  unfold cellReads
  by_cases h : y < g.dims.1 + 1
  · rw [dif_pos h, dif_pos h, the_feed_back_leaves_every_cell_of_a_place_as_drawn]
  · rw [dif_neg h, dif_neg h]
    by_cases h' : y - (g.dims.1 + 1) < g.dims.2 + 1
    · rw [dif_pos h', dif_pos h', the_feed_back_leaves_every_other_cell_off_the_list_as_drawn g i j z _
        (fun e => hy (by have := congrArg Fin.val e; simp only at this; omega))]
    · rw [dif_neg h', dif_neg h']

variable (b : Expr) (hc : g.content i = .beside (.cross (.var (g.dims.1 + 1 + j.val))) b)
  (hb : Without (g.dims.1 + 1 + j.val) b)

include hc hb

/-- **1. What is drawn at a place beside its re-entering mark is met again by the mark at every step.** After `n` steps of the
feed-back the cell inside the mark reads the form of `b` beside the mark, `n` deep. -/
theorem what_is_drawn_at_the_place_is_met_again (n : ℕ) (z : St g) :
    value (((runWire g.dims (feedBack g i j))^[n] z).2 j) =
      eval (cellReads g.dims z) ((beside_the_mark b)^[n] (.var (g.dims.1 + 1 + j.val))) := by
  have others : ∀ (n : ℕ) (y : ℕ), y ≠ g.dims.1 + 1 + j.val →
      cellReads g.dims ((runWire g.dims (feedBack g i j))^[n] z) y = cellReads g.dims z y := by
    intro n y hy
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', every_other_cell_reads_the_same g i j _ y hy, ih]
  induction n with
  | zero => exact (what_a_cell_off_the_list_reads g.dims z j).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      after_the_feed_back_its_cell_reads_what_was_drawn_at_the_place, hc]
    change (!(cellReads g.dims _ (g.dims.1 + 1 + j.val)) || eval (cellReads g.dims _) b) =
      (!(eval (cellReads g.dims z) ((beside_the_mark b)^[n] _)) || eval (cellReads g.dims z) b)
    rw [what_a_cell_off_the_list_reads, ih, read_alike _ (others n) b hb]

/-- **2. So it stands in the mark, and beside it, at once.** From the first step on, the cell reads the mark with `b` in it, one
less deep, and `b` beside. -/
theorem so_it_stands_in_the_mark_and_beside_it (n : ℕ) (z : St g) :
    value (((runWire g.dims (feedBack g i j))^[n + 1] z).2 j) =
      eval (cellReads g.dims z) (.beside ((in_the_mark b)^[n] (.cross (.var (g.dims.1 + 1 + j.val)))) b) := by
  rw [what_is_drawn_at_the_place_is_met_again g i j b hc hb, Function.iterate_succ_apply]
  exact congrArg (eval (cellReads g.dims z)) (beside_and_in_are_one_form b (.cross (.var (g.dims.1 + 1 + j.val))) n)

end place

section instance_

open LawsOfForm APFMark.Inside

/-- The condition is met: a context of that world has a second thing drawn at the place, beside its mark. -/
theorem the_condition_is_met : markAndAnother.content 0 = .beside (.cross (.var (0 + 1 + (0 : Fin 2).val))) (.var 2) ∧
    Without (0 + 1 + (0 : Fin 2).val) (.var 2) := ⟨rfl, by simp [Without]⟩

end instance_

section legs

open APFSib.FormInSteps APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OwnStep APFSib.SecondStays APFSib.StandsIn

/-- **3. A form's own sides and what is set in it pass the same legs.** With nothing set there, the counted step of the sides is the
step of the sides. -/
theorem the_sides_pass_the_same_legs {P : Type} (F : Form P) (v : P → Bool) :
    counted F 0 (count ∘ v) = count ∘ F.step v := by
  funext p
  cases h : F.crossed p <;> cases k : v (F.src p) <;> simp [counted, Form.step, count, h, k]

/-- **4. The two legs of the re-entering mark are one quarter turn,** for the mark's own sides and for whatever is set in it. -/
theorem the_two_legs_are_one_quarter_turn (b v : Fin 2 → ℤ) :
    two (counted reEnteringMark b v) = quarter * two v + two b := by
  apply Zsqrtd.ext <;> simp [two, counted, reEnteringMark, quarter]

theorem two_parts (x : G) : two (parts x) = x := by apply Zsqrtd.ext <;> simp [two, parts]

/-- **5. What stands in the first's re-entering mark comes round by the mark's own two legs.** In Sib's `inside`, the one knock of
what has crossed is the counted step of the mark, and the second is what is set in it. -/
theorem what_stands_in_the_mark_passes_its_two_legs (c : CtxN 1) {s : FamilyN 1} (h : settled s) (n : ℕ) :
    reading (inside c s (n + 1)) 0 =
      two (counted reEnteringMark (parts (sign ((at_ n c 0).2 3) * reading s 0)) (parts (reading (inside c s n) 0))) := by
  rw [the_two_legs_are_one_quarter_turn, two_parts, two_parts, inside_number c h]

end legs

section sense

open Auditor259 Auditor262

/-- **6. The two go round alike: the product. Opposite ways: the opposite pairing. And both of these whichever way the mark goes.** -/
theorem alike_or_opposite (c s : GaussianInt) :
    driven 1 1 c s 4 = 2 * quarter ^ 3 * (c * s) ∧ driven 3 3 c s 4 = 2 * quarter * (c * s) ∧
      driven 1 3 c s 4 = 2 * quarter * (star c * s) ∧ driven 3 1 c s 4 = 2 * quarter ^ 3 * (star c * s) := by
  obtain ⟨x, y⟩ := c
  obtain ⟨z, w⟩ := s
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply Zsqrtd.ext <;> simp [driven, quarter, pow_succ] <;> ring)

/-- By the calculus's plain crossing, two quarter turns a step, nothing is held after a round. So the quarter turn is needed. -/
theorem by_plain_crossing_nothing_is_held (c s : GaussianInt) : driven 1 2 c s 4 = 0 := by
  obtain ⟨x, y⟩ := c
  obtain ⟨z, w⟩ := s
  apply Zsqrtd.ext <;> simp [driven, quarter, pow_succ]

/-- **7. The feed-back alone, counted, leaves nothing of the second after a round.** The earlier number comes round by a quarter
turn and the second is added as it is, four times: what was there is back, whatever the second is. So what makes the pair is that
the first's mark, drawn or not at that moment, turns the second over. -/
theorem fed_back_as_it_is_nothing_of_it_is_left (x s : GaussianInt) :
    quarter * (quarter * (quarter * (quarter * x + s) + s) + s) + s = x := by
  have q2 : quarter * quarter = -1 := by decide
  linear_combination ((quarter * quarter - 1) * x + (quarter + 1) * s) * q2

end sense

end Builder.AtThePlace602
