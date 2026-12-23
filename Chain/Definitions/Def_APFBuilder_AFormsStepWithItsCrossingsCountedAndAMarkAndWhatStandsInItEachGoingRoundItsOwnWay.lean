/-
name: APFBuilder_AFormsStepWithItsCrossingsCountedAndAMarkAndWhatStandsInItEachGoingRoundItsOwnWay
title: A form's step with its crossings counted, and a mark and what stands in it, each going round its own way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/602, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. Without: a cell is not drawn in an expression. markAndAnother: one place, with a mark drawn at it and another cell beside.
 2. counted, count: one step of a form with its crossings counted and something set in it; a mark as a sign.
 3. two, parts: a number from its two places, and back.
 4. driven: what stands in a mark, the mark going round by a quarter turns a step and what stands in it by v.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFMark_the_feed_back_of_a_mark_into_the_cell_inside_it_is_the_wave_unheld_the_side_turns_over_at_every_step_and_held_by_its_record_the_side_stays_while_the_wave_runs_on_unseen
import Theorems.Thm_APFSib_from_first_principles_a_distinctions_two_sides_are_two_places_and_a_value_passes_between_places_one_step_per_passing_so_the_re_entering_mark_is_the_knock
import Definitions.Def_APFSib_BInTheMarkBBesideTheMarkAndTheFourWaysOfStandingAtTheFirstsMarks
import Theorems.Thm_APFSib_beside_the_mark_and_in_the_mark_are_one_form_where_the_whole_space_re_enters_the_mark_and_at_each_of_four_ways_of_standing_a_turn_of_either_is_a_turn_of_it

set_option autoImplicit false

namespace Builder.AtThePlace602

section place

open LawsOfForm APFMark.Inside APFSib.OneSide

/-- The cell `x` is not drawn in the expression. -/
def Without (x : ℕ) : Expr → Prop
  | .blank => True
  | .var y => y ≠ x
  | .cross a => Without x a
  | .beside a b => Without x a ∧ Without x b

variable (g : Ctx) (i : Fin (g.dims.1 + 1)) (j : Fin (g.dims.2 + 1))

variable (b : Expr) (hc : g.content i = .beside (.cross (.var (g.dims.1 + 1 + j.val))) b)
  (hb : Without (g.dims.1 + 1 + j.val) b)

include hc hb

end place

section instance_

open LawsOfForm APFMark.Inside

/-- One place, and drawn at it a mark with cell 1 inside, and cell 2 beside the mark. -/
def markAndAnother : Ctx where
  dims := (0, 1)
  content := fun _ => .beside (.cross (.var 1)) (.var 2)
  free := fun v => by
    cases h : v 0
    · exact ⟨((fun _ => Form.blank, fun k => if k = 0 then marked else Form.blank) : APFMark.Listed.St (0, 1)), fun i => by
        fin_cases i; exact h.symm⟩
    · exact ⟨((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Listed.St (0, 1)), fun i => by
        fin_cases i; exact h.symm⟩

end instance_

section legs

open APFSib.FormInSteps APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OwnStep APFSib.SecondStays APFSib.StandsIn

/-- One step of a form with its crossings counted: each place takes the count of the place it reads, as it was, turned over if it
reads it crossed; and what is set there at that step is added. -/
def counted {P : Type} (F : Form P) (b v : P → ℤ) : P → ℤ := fun p => (if F.crossed p then -v (F.src p) else v (F.src p)) + b p

/-- A mark counted: one if not drawn, minus one if drawn. -/
def count (x : Bool) : ℤ := if x then -1 else 1

/-- The number of the two places: the outside, and the inside a quarter turn on. -/
def two (v : Fin 2 → ℤ) : G := ⟨v 0, v 1⟩

/-- The two parts of a number. -/
def parts (x : G) : Fin 2 → ℤ := ![x.re, x.im]

end legs

section sense

open Auditor259 Auditor262

/-- What stands in a mark that goes round by `a` quarter turns a step, when what stands in it comes round by `v` a step. The mark
turns the second over by the first part of its number at that moment. -/
def driven (a v : ℕ) (c s : GaussianInt) : ℕ → GaussianInt
  | 0 => 0
  | n + 1 => quarter ^ v * driven a v c s n + ((quarter ^ (a * n) * c).re : GaussianInt) * s

end sense

end Builder.AtThePlace602
