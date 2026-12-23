/-
name: APFSib_BInTheMarkBBesideTheMarkAndTheFourWaysOfStandingAtTheFirstsMarks
title: b in the mark, b beside the mark, and the four ways of standing at the first's marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 19:49 and 19:53 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. in_the_mark, beside_the_mark: one step of each re-entering form.
 2. mark_at, standing, turn_of_the_whole: the mark stood at, what is held after n steps, and the turn between the four.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_LawsOfForm_Algebra
import Definitions.Def_APFSib_WhatIsInsideTheFirstsReEnteringMarkAfterSomeOfItsOwnSteps
import Theorems.Thm_APFSib_if_the_one_occupant_stands_in_the_others_re_entering_mark_a_whole_round_is_the_four_crossings_of_its_own_step_and_a_turn_of_either_is_a_turn_of_what_is_inside

set_option autoImplicit false

namespace APFSib.OneSide

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OwnStep APFSib.SecondStays APFSib.StandsIn

section calculus

open LawsOfForm

/-- `b` in the mark, and the form re-enters the mark. -/
def in_the_mark (b : Expr) (f : Expr) : Expr := .cross (.beside f b)

/-- `b` beside the mark, and the whole space re-enters the mark. -/
def beside_the_mark (b : Expr) (g : Expr) : Expr := .beside (.cross g) b

end calculus

/-- The mark the second stands at: the first's cell 3 or its cell 7, as it is or crossed. -/
def mark_at (inner crossed : Bool) (c : CtxN 1) : Bool :=
  if inner then xor crossed ((c 0).2 7) else xor crossed ((c 0).2 3)

/-- What is held after `n` of the first's own steps, the second standing at that mark throughout. -/
def standing (inner crossed : Bool) (c : CtxN 1) (s : FamilyN 1) : ℕ → FamilyN 1
  | 0 => []
  | n + 1 => advance (standing inner crossed c s n) ++ arm (mark_at inner crossed (at_ n c)) s

/-- Which turn of the whole: none at the outer mark, three quarters at the inner, a half more where it is crossed. -/
def turn_of_the_whole (inner crossed : Bool) : G := (if inner then quarter ^ 3 else 1) * sign crossed

end APFSib.OneSide
