/-
name: APFSib_WhatTwoOccupantsWithAnyNumberOfRingsHoldAsTheWholeProfileOfAReading
title: What two occupants with any number of rings hold, as the whole profile of a reading
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from the word "joint", attacked and made firm, Closet 4c5bd80aa, 23 December 2026, on the author's word to him of 08:25, "can we strengthen sibs argument? this needs to be
 bulletproof"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Turns: how far each ring of each of the two has turned. held: what a reading gives after every run from a state. IsJoint: the four conditions, with `NoSide` for the rings of the first. IsSum, IsDifference: held
 alike exactly when every sum, or every difference, is the same. StandsStill, ChangesOnEveryRun, OneOwnStep, OverIsAHold, AsOneOccupantsRings: the statements that decide. after: a run of the two, step by step.
 turnOf, turnsOf: how far a ring has turned, read off its two outputs.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFB06_JointByTheTie
import Definitions.Def_APFSib_AFamilyOfReadingsOfTwoRingsReadAsANumberAndOneOfFourRingsReadAsAJointOfTwo
import Definitions.Def_APFSib_BothOfTwoStepRawJointsSideBySideAndAReadingThatReEntersWhenBothStep
import Theorems.Thm_APFSib_the_four_rings_of_one_context_held_as_pairs_of_its_two_members_read_pairOf_and_a_step_of_either_is_the_one_quarter_turn_of_whatever_joint_it_reads
import Theorems.Thm_APFSib_what_the_fold_leaves_out_of_a_raw_joint_is_what_is_as_it_was_after_both_step_and_if_what_two_hold_re_enters_then_a_turn_of_either_is_the_same

set_option autoImplicit false

namespace APFSib.TheForkOnAnyRings

open APFPaper1.RecordOccupant

variable {m n : ℕ} {X : Type*}

/-- how far each ring of the first, and each ring of the second, has turned -/
abbrev Turns (m n : ℕ) := (Fin m → ZMod 4) × (Fin n → ZMod 4)

/-- the first's own step: everything that is its own takes one step -/
def one₁ : Turns m n := (fun _ => 1, 0)

/-- the second's own step -/
def one₂ : Turns m n := (0, fun _ => 1)

/-- **B01.** "A physical object is its admissible continuation profile." Let `r` be any reading whatever. What is held in the state
`x` is what `r` gives after every run of the two from there. A run may turn each ring by its own amount, as a hold of the world of held
rings does (`Hold.act`, `unit_of_a_hold`). -/
def held (r : Turns m n → X) (x : Turns m n) : Turns m n → X := fun z => r (x + z)

/-- A state allowed by what is held: it is held alike. -/
def heldAs (w : Turns m n → X) (r : Turns m n → X) (y : Turns m n) : Prop := held r y = w

/-- a distinction of one ring of the first by itself: any yes or no about how far it has turned -/
def ofRing (i : Fin m) (d : ZMod 4 → Bool) (y : Turns m n) : Bool := d (y.1 i)

/-- **What the two hold together is joint.** -/
structure IsJoint (r : Turns m n → X) : Prop where
  /-- each keeps what it tells by itself: how its own rings stand to one another -/
  keeps₁ : ∀ x y, held r x = held r y → ∀ i i', x.1 i - x.1 i' = y.1 i - y.1 i'
  keeps₂ : ∀ x y, held r x = held r y → ∀ j j', x.2 j - x.2 j' = y.2 j - y.2 j'
  /-- B06, irreducibly joint, in the tree's own words: "every member of the group has no side". No yes or no about how far a ring of
  the first has turned has a side, given what is held. -/
  noSide : ∀ x i (d : ZMod 4 → Bool), (∃ s t, d s ≠ d t) → NoSide (ofRing (n := n) i) (fun w y => heldAs w r y) {held r x} d
  /-- something is held: the first turned right over is told -/
  told : ∃ x, held r (x + (one₁ + one₁)) ≠ held r x

/-- held alike exactly when every sum of a turn of the one and a turn of the other is the same -/
def IsSum (r : Turns m n → X) : Prop := ∀ x y, held r x = held r y ↔ ∀ i j, x.1 i + x.2 j = y.1 i + y.2 j

/-- held alike exactly when every difference is the same -/
def IsDifference (r : Turns m n → X) : Prop := ∀ x y, held r x = held r y ↔ ∀ i j, x.1 i - x.2 j = y.1 i - y.2 j

/-- both have taken their step, and what they hold is as it was -/
def StandsStill (r : Turns m n → X) : Prop := ∀ x, held r (x + one₁ + one₂) = held r x

/-- a run of the two: at moment `k` the first steps if `w k`, and the second if not -/
def after (w : ℕ → Bool) : ℕ → Turns m n
  | 0 => 0
  | k + 1 => after w k + if w k then one₁ else one₂

/-- **Held, in any order.** "A state is held on a distinction when ... the distinction re-enters along it", and an occupant holds every
distinction its context can make (record 250). No order is fixed between the two. So a yes or no of what they hold that changes on
one run changes on every run on which each of them goes on taking its step. -/
def ChangesOnEveryRun (r : Turns m n → X) : Prop := ∀ d : Turns m n → Bool, (∀ x y, held r x = held r y → d x = d y) →
  (∃ w k, d (after w k) ≠ d 0) → ∀ w : ℕ → Bool, (∀ N, ∃ k, N ≤ k ∧ w k = true) → (∀ N, ∃ k, N ≤ k ∧ w k = false) →
    ∃ k, d (after w k) ≠ d 0

/-- **One own step.** What they hold is one thing. Each one's step does the one step `K` to it, or leaves it where it is. -/
def OneOwnStep (r : Turns m n → X) : Prop := ∃ K : (Turns m n → X) → (Turns m n → X),
  ((∀ x, held r (x + one₁) = K (held r x)) ∨ ∀ x, held r (x + one₁) = held r x) ∧
  ((∀ x, held r (x + one₂) = K (held r x)) ∨ ∀ x, held r (x + one₂) = held r x)

/-- **Changing over (builder 636, line 2),** for two with as many rings each: it is a hold of what they hold, some change `P` of it
that goes with its turn. -/
def OverIsAHold (r : Turns m m → X) : Prop := ∃ P : (Turns m m → X) → (Turns m m → X),
  (∀ x y, P (held r x) = held r y → P (held r (x + one₁)) = held r (y + one₁)) ∧ ∀ x, held r (x.2, x.1) = P (held r x)

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.OneContextIsP10

open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWays (Joint2 pairOf cmul jquarter quarter)

/-- how far a ring has turned, read off its two outputs -/
def turnOf : Bool → Bool → ZMod 4
  | false, false => 0
  | true, false => 1
  | true, true => 2
  | false, true => 3

/-- how far each ring of a reading has turned -/
def turnsOf (a : Outs m) : Fin m → ZMod 4 := fun i => turnOf (a (i, false)) (a (i, true))

end

/-- the members of the group: every yes or no about how far one ring has turned, for every ring of the two -/
def member (e : (Fin m ⊕ Fin n) × (ZMod 4 → Bool)) (y : Turns m n) : Bool := e.2 (Sum.elim y.1 y.2 e.1)

/-- the yes or no "it has turned just so far" -/
def justSo (a : ZMod 4) : ZMod 4 → Bool := fun s => decide (s = a)

/-- the same reading, with the second read in the mirror -/
def mirrored (r : Turns m n → X) : Turns m n → X := fun x => r (x.1, -x.2)

/-- how far each ring has turned, with the rings of the two set side by side as the rings of one -/
def sideBySide (x : Turns m n) : Fin m ⊕ Fin n → ZMod 4 := Sum.elim x.1 x.2

/-- What the two hold is read just as one occupant with all their rings side by side is read: every ring against every other. -/
def AsOneOccupantsRings (r : Turns m n → X) : Prop := ∀ x y, held r x = held r y ↔
  ∀ e e', sideBySide x e - sideBySide x e' = sideBySide y e - sideBySide y e'

end APFSib.TheForkOnAnyRings
