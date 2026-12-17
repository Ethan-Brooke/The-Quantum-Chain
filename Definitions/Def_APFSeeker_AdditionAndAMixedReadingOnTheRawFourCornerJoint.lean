/-
APF Foundation Ledger — private research, Seeker 231A
name: APFSeeker_AdditionAndAMixedReadingOnTheRawFourCornerJoint
title: Coordinate addition on the original joint and a mixed reading with a sign from another corner
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565 and 566, rows 556 and 557, Seeker 231.
statement: Coordinate addition on the original joint and a mixed reading with a sign from another corner.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Theorems.Thm_APFOccupant_the_raw_joint_of_two_ways_folds_onto_the_paper_6_joint_the_raw_pair_to_the_pair_both_knocks_to_its_quarter_turn_the_factor_of_two_kept_and_sibs_steps_on_it

set_option autoImplicit false

namespace Seeker.Mixed231

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFOccupant.RankFour

def join (x y : Joint) : Joint :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def sum4 (x y : Raw4) : Raw4 :=
  ⟨join x.b00 y.b00,join x.b01 y.b01,join x.b10 y.b10,join x.b11 y.b11⟩

def blocks (f : Joint → Joint) (x : Raw4) : Raw4 :=
  ⟨f x.b00, f x.b01, f x.b10, f x.b11⟩

/-- One background and one increment suffice to compare a joint with its canonical representative. -/
def background (x : Joint) : Joint := ⟨x.a, x.b + x.c, x.c, 0⟩

def increment (x : Joint) : Joint := ⟨-x.c, 0, x.d, 0⟩

def stableInContext {T : Type*} (R : Raw4 → T) : Prop :=
  ∀ x y, R (sum4 x (knockFirst y)) = R (sum4 x (knockSecond y))

/-- Invariant under both quarter turns, odd under complex conjugation. -/
def twist (x : Joint) : ℤ :=
  let p := x.a + x.d
  let q := x.b - x.c
  p * q * (p ^ 2 - q ^ 2)

def mixed (x : Raw4) : GaussianInt :=
  if twist x.b11 < 0 then -fold x.b00 else fold x.b00

def emptyBlock : Joint := ⟨0,0,0,0⟩

def alone (x : Joint) : Raw4 := ⟨x,emptyBlock,emptyBlock,emptyBlock⟩

def off (x y z : Joint) : Raw4 := ⟨emptyBlock,x,y,z⟩

end Seeker.Mixed231
