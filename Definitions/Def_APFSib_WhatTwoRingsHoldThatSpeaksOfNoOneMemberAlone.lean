/-
name: APFSib_WhatTwoRingsHoldThatSpeaksOfNoOneMemberAlone
title: What two rings hold that speaks of no one member alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from B06's word "joint", Closet 602c0fca3, 23 December 2026, on the author's word to him of 08:08, "we can strengthen this further  - do it"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Joined: the four conditions. Shared, Opposite: a turn of either is the same change, or each is the other taken back. OverIsAHold, ReEntersWhenBothStep, OneOwnStep: the three statements. difference, theSum,
 bothPorts: three readings of a raw joint in whole numbers. block, HeldAlike, family: at every pair of rings of two sides each.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Module
import Definitions.Def_APFSib_TheTwoArrivalsTheirSumTheirDifferenceAndAReceiverThatDoesNotSayWho
import Theorems.Thm_APFSib_if_what_is_received_of_two_steps_adds_up_and_does_not_say_whose_step_is_whose_it_is_received_of_their_sum_and_a_step_of_either_is_the_same

set_option autoImplicit false

namespace APFSib.SpeaksOfNoOneAlone

open APFOccupant.RankFour APFPaper6.TurnRule3 APFPaper6.TwoWays APFOccupant.TwoOccupants APFSib.WhatStandsStill

open APFSib.WhoSpokeIsNotSaid

variable {W : Type*} [AddCommGroup W]

/-- the pair with neither ring turned -/
def one : Joint := ⟨1, 0, 0, 0⟩

/-- the second ring turned `k` times -/
def turnedB : ℕ → Joint → Joint
  | 0, x => x
  | k + 1, x => knockB (turnedB k x)

/-- **What a ring of the one and a ring of the other hold together,** `F x` being what is held of the raw pair or family `x`. -/
structure Joined (F : Joint → W) : Prop where
  /-- ways side by side add -/
  adds : ∀ x y, F (add1 x y) = F x + F y
  /-- B01: what a step does to what is held is fixed by what is held -/
  acts : ∀ x y, F x = F y → F (knockA x) = F (knockA y) ∧ F (knockB x) = F (knockB y)
  /-- B06, irreducibly joint: it speaks of no one member alone. Turn the first once, and some turn of the second leaves what is
  held as it was. Asked of one pair. -/
  noOneAlone : ∃ k : ℕ, F (knockA (turnedB k one)) = F one
  /-- it is held: turned right over it is not what it was -/
  held : F (neg1 one) ≠ F one

/-- a turn of the first and a turn of the second are one and the same change -/
def Shared (F : Joint → W) : Prop := ∀ x, F (knockA x) = F (knockB x)

/-- a turn of the first is a turn of the second taken back -/
def Opposite (F : Joint → W) : Prop := ∀ x, F (knockA x) = -F (knockB x)

/-- the two rings changed over -/
def over (x : Joint) : Joint := ⟨x.a, x.c, x.b, x.d⟩

/-- `k` turns of the first -/
def turnedA : ℕ → Joint → Joint
  | 0, x => x
  | k + 1, x => knockA (turnedA k x)

/-- **Builder 636, line 2.** Changing the two over is a hold of what they hold: some change `P` of it that goes with its turn.
(Record 244 says more: that it is no change at all.) -/
def OverIsAHold (F : Joint → W) : Prop := ∃ P : W → W, (∀ x y, P (F x) = F y → P (F (knockA x)) = F (knockA y)) ∧
  ∀ x, F (over x) = P (F x)

/-- What they hold does not stand still when both have taken their step. -/
def ReEntersWhenBothStep (F : Joint → W) : Prop := F (knockA (knockB one)) ≠ F one

/-- What they hold is one thing with one own step: either's step does that step to it, or leaves it where it is (record 247). -/
def OneOwnStep (F : Joint → W) : Prop := ∃ K : W → W, ((∀ x, F (knockA x) = K (F x)) ∨ ∀ x, F (knockA x) = F x) ∧
  ((∀ x, F (knockB x) = K (F x)) ∨ ∀ x, F (knockB x) = F x)

/-- nothing held is nought when taken some number of times over -/
def Free (W : Type*) [AddCommGroup W] : Prop := ∀ (n : ℤ) (w : W), n ≠ 0 → n • w = 0 → w = 0

/-- the difference: what the one is against the other -/
def difference (x : Joint) : ℤ × ℤ := (x.a + x.d, x.b - x.c)

/-- the sum -/
def theSum (x : Joint) : ℤ × ℤ := ((fold x).re, (fold x).im)

/-- both at once, which is Void's two ports -/
def bothPorts (x : Joint) : (ℤ × ℤ) × (ℤ × ℤ) := (theSum x, difference x)

/-- the block of heading `i` of the first and heading `j` of the second -/
def block (R : Raw4) : Fin 2 → Fin 2 → Joint
  | 0, 0 => R.b00
  | 0, 1 => R.b01
  | 1, 0 => R.b10
  | 1, 1 => R.b11

variable (F : Fin 2 → Fin 2 → Joint → W)

/-- held alike at every pair of a ring of the one and a ring of the other -/
def HeldAlike (R S : Raw4) : Prop := ∀ i j, F i j (block R i j) = F i j (block S i j)

def zeroRaw : Raw4 := zero4

/-- a family of pairs, side by side -/
def family (L : List (Num4 × Num4)) : Raw4 := (L.map fun p => raw4 p.1 p.2).foldr add4 zeroRaw

end APFSib.SpeaksOfNoOneAlone
