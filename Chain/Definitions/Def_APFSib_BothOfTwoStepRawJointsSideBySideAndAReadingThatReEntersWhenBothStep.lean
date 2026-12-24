/-
name: APFSib_BothOfTwoStepRawJointsSideBySideAndAReadingThatReEntersWhenBothStep
title: Both of two step, raw joints side by side, and a reading that re-enters when both step
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, what P10 leaves out is what stands still, Closet 18abe44aa, 22 December 2026, on the author's word to him of 21:18, "Read the logbook again"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 both: one own step of each. add4, neg4, nought: raw joints side by side, the reverse, and the joint that holds nought. Adds: a sum is read as the sum. IsHeld: wherever something is read, some yes or no of
 it re-enters along `both`, with every record kept allowing it (`HeldOnD`). mirror, mirrorOnTwoRings, bothSheets, withTheFirstSign, voidsFourHeadings: the rivals.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFOccupant_the_raw_joint_of_two_ways_folds_onto_the_paper_6_joint_the_raw_pair_to_the_pair_both_knocks_to_its_quarter_turn_the_factor_of_two_kept_and_sibs_steps_on_it
import Definitions.Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords

set_option autoImplicit false

namespace APFSib.WhatStandsStill

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.Basement

/-- both of the two take their own step -/
def both (R : Raw4) : Raw4 := knockFirst (knockSecond R)

def add1 (x y : Joint) : Joint := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def neg1 (x : Joint) : Joint := ⟨-x.a, -x.b, -x.c, -x.d⟩

/-- raw joints side by side, coordinate by coordinate -/
def add4 (R S : Raw4) : Raw4 := ⟨add1 R.b00 S.b00, add1 R.b01 S.b01, add1 R.b10 S.b10, add1 R.b11 S.b11⟩

def neg4 (R : Raw4) : Raw4 := ⟨neg1 R.b00, neg1 R.b01, neg1 R.b10, neg1 R.b11⟩

/-- the joint that holds nought -/
def nought : Joint2 := (⟨0,0,0,0⟩, ⟨0,0,0,0⟩)

section

variable {W : Type*} [AddCommGroup W]

/-- What two occupants hold: something read of the raw joint, a sum read as the sum (P10's first sentence). It may be
on any number of rings, and in any order. -/
def Adds (J : Raw4 → W) : Prop := ∀ R S, J (add4 R S) = J R + J S

/-- **Held, as installed.** Wherever the two hold something, some yes or no of it re-enters along their own
re-entry, when both take their step; and every record kept allows it (`HeldOnD`, the tree's own). -/
def IsHeld {Rec : Type*} (allows : Rec → Raw4 → Prop) (K : Finset Rec) (J : Raw4 → W) : Prop :=
  ∀ R, J R ≠ 0 → ∃ d : W → Bool, HeldOnD (fun d S => d (J S)) allows K both d R

end

/-- a joint of the two on one heading of each -/
def on (x : Joint) : Raw4 := ⟨x, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩, ⟨0,0,0,0⟩⟩

/-- a way at rest on its first heading, both its signs alike -/
def u : Num4 := ⟨1, 1, 0, 0⟩

/-- two alike, and the same pair after both have taken their step, side by side -/
def pairAndNext : Raw4 := add4 (raw4 u u) (both (raw4 u u))

def mirror (R : Raw4) : ℤ × ℤ := (R.b00.a + R.b00.d, R.b00.b - R.b00.c)

def mirrorOnTwoRings (R : Raw4) : (ℤ × ℤ) × (ℤ × ℤ) := (mirror R, (R.b00.a + R.b00.d, R.b00.c - R.b00.b))

def bothSheets (R : Raw4) : GaussianInt × (ℤ × ℤ) := (fold R.b00, mirror R)

def withTheFirstSign (R : Raw4) : ℤ × ℤ := (R.b00.a - R.b00.d + R.b00.a, R.b00.b + R.b00.c)

def voidsFourHeadings (R : Raw4) : ℤ × ℤ := (R.b00.a - R.b00.d, R.b00.a + R.b00.d)

end APFSib.WhatStandsStill
