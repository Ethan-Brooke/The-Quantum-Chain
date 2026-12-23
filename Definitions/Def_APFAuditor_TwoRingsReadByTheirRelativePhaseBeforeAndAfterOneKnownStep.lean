/-
name: APFAuditor_TwoRingsReadByTheirRelativePhaseBeforeAndAfterOneKnownStep
title: Two rings read by their relative phase before and after one known step
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 298 and 298A, Closet branches auditor/298-41cfc28f and auditor/298A-8243ddd0, 23 December 2026, on Sib 667 and 668 and builder 642 to 644; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Turns, one, held, heldAs, ofRing, IsJoint, step, beforeAndAfter, theFirstStepped, WhoSteppedIsOpen: from Sib's fork and builder 642, word for word, in a name space of the Auditor's own. diff, cut, single, both, move: the
 relative phase, the state at either cut, one ring there, both readings, and one turn given to both rings. D, reads, answer, atCut, number, has: the single phase tests, and the answer to who stepped.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFB06_JointByTheTie
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace APFAuditor.Test298

open APFPaper1.RecordOccupant APFB06.ByTheTie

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

/-- a step of the one, or a step of the other -/
def step (b : Bool) : Turns m n := if b then one₁ else one₂

/-- what they held before a step was taken and what they hold after it -/
def beforeAndAfter (r : Turns m n → X) (s : Turns m n × Bool) : (Turns m n → X) × (Turns m n → X) := (held r s.1, held r (s.1 + step s.2))

/-- "the first is the one that stepped": a yes or no about the first by itself -/
def theFirstStepped (_ : Unit) (s : Turns m n × Bool) : Bool := s.2

/-- **B06, "every member of the group has no side", said of what the two do.** A step has been taken. Given what they held before it and what
they hold after it, "the first is the one that stepped" has no side, in the tree's own `NoSide`. -/
def WhoSteppedIsOpen (r : Turns m n → X) : Prop :=
  ∀ s, NoSide theFirstStepped (fun w s' => beforeAndAfter r s' = w) {beforeAndAfter r s} ()

abbrev T := Turns 1 1

abbrev S := T × Bool

def diff (x : T) : ZMod 4 := x.1 0 - x.2 0

def cut (s : S) (later : Bool) : T := if later then s.1 + step s.2 else s.1

def single (s : S) (later first : Bool) : ZMod 4 :=
  if first then (cut s later).1 0 else (cut s later).2 0

def both (s : S) := beforeAndAfter diff s

def move (s : S) (t : ZMod 4) : S :=
  (s.1 + ((fun _ => t),(fun _ => t)),s.2)

/-- A static member asks only about one ring at one specified cut. -/
abbrev D := Bool × Bool × ZMod 4

def reads (d : D) (s : S) := decide (single s d.1 d.2.1 = d.2.2)

def answer (s : S) (x : S) := decide (x.2 = s.2)

/-- Separate check on each cut, with only that cut's members.
Only the relative phase of the specified cut is retained. -/
abbrev DS := Bool × ZMod 4

def atCut (l : Bool) (d : DS) (x : S) := reads (l,d) x

def number (l : Bool) (x : S) := single x l true - single x l false

def has (l : Bool) (w : ZMod 4) (x : S) := number l x = w

end APFAuditor.Test298
