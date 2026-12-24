/-
name: APFSib_TheSixteenStepsOfTwoAndAStepThatDoesNotSayWhichIsWhich
title: The sixteen steps of two, and a step that does not say which is which
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the own step of the two need not be picked, Closet 7facc3823, 22 December 2026, on the author's word to him of 21:48, "Read it again"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 step, stepOfTwo: p own steps of the one and q of the other, on their joint and on the two themselves. over1, changeOver: the two changed over. SaysNotWhich: changed over, it is the same step.
 IsHeldAlong: held along a given step. back: the mirror's fold of a block.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_BothOfTwoStepRawJointsSideBySideAndAReadingThatReEntersWhenBothStep
import Theorems.Thm_APFSib_what_the_fold_leaves_out_of_a_raw_joint_is_what_is_as_it_was_after_both_step_and_if_what_two_hold_re_enters_then_a_turn_of_either_is_the_same

set_option autoImplicit false

namespace APFSib.TheTwosOwnStep

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.Basement APFSib.WhatStandsStill

/-- `p` own steps of the one and `q` own steps of the other -/
def step (p q : Fin 4) (R : Raw4) : Raw4 := knockFirst^[p.val] (knockSecond^[q.val] R)

/-- the two changed over: the one's headings and signs in the other's place -/
def over1 (x : Joint) : Joint := ⟨x.a, x.c, x.b, x.d⟩

def changeOver (R : Raw4) : Raw4 := ⟨over1 R.b00, over1 R.b10, over1 R.b01, over1 R.b11⟩

/-- the same, done to the two themselves: `p` own steps to the one's number and `q` to the other's -/
def stepOfTwo (p q : Fin 4) (o : Num4 × Num4) : Num4 × Num4 := (quarter^[p.val] o.1, quarter^[q.val] o.2)

/-- A step of the two that does not say which is which: change the two over, and it is the same step. It is said of the
two themselves. -/
def SaysNotWhich (S : Num4 × Num4 → Num4 × Num4) : Prop := ∀ x y, S (y, x) = ((S (x, y)).2, (S (x, y)).1)

section

variable {W : Type*} [AddCommGroup W]

/-- Held along a step `S`: wherever the two hold something, a sum of pairs or a pair, some yes or no of it re-enters along
`S`, and every record kept allows it. `IsHeld` is this with `both`. -/
def IsHeldAlong {Rec : Type*} (allows : Rec → Raw4 → Prop) (K : Finset Rec) (S : Raw4 → Raw4) (J : Raw4 → W) : Prop :=
  ∀ R, J R ≠ 0 → ∃ d : W → Bool, HeldOnD (fun d T => d (J T)) allows K S d R

end

/-- the mirror's fold of a block -/
def back (x : Joint) : ℤ × ℤ := (x.a + x.d, x.b - x.c)

end APFSib.TheTwosOwnStep
