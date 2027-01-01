/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file states them in Lean.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Paper50Statement

/-!
# The foundation

This file states everything that is put in, and it proves nothing. There are three parts.

1. **The calculus on rows** (`Calc`), which follows the calculus of Spencer-Brown's *Laws of Form*: marks side by side have
   no order, a crossing that is made again is no crossing, and equals may be substituted for equals.
2. **The meanings of the words:** the ring, a system, a run, a question, a record, one thing, how often, everything. They
   are the definitions of this file, and for the ring those of `Paper50Statement.lean`.
3. **One statement about the world:**

> The occupant is everything. There is only one, and it is finite.

Its content is the structure `AsWritten` at the end of the file, for an `Occupant`, which has finitely many states and one
rule.

## What is taken from Paper 50

The published file `Paper50Statement.lean` can also be read by itself. The following definitions come from it.

* `State` is the setting of a strip, one of four, and `next` is one step around the ring of four.
* `z` is the amplitude `±1 ± i` of a setting.
* `Move` is a step of one strip or an exchange of two. `Process` is a sequence of moves. `CoherentSum` is a list of
  processes that are performed together, with no record of which.
* `Moments n` is a run on `n` strips, given by the settings that occur at each strip, and `onMoments` is the action of an
  operation on a run.
* `NoLoss` states that an operation multiplies the squared norm of every vector by one positive number.

The strip itself is drawn in the calculus of the mark in `TheMark.lean` and `DrawnWhole.lean`.
-/

set_option autoImplicit false

open Matrix Complex Filter Topology

/-! ## Runs, operations and questions -/

namespace Paper50.OneDrawing

variable {n : ℕ}

/-- A run together with what is done and asked after it. The cases are a run, one move, two alternatives side by side,
one further strip, and a question. -/
inductive Act : ℕ → Type
  | run {n : ℕ} (M : Moments n) : Act n
  | move {n : ℕ} (p : Act n) (m : Move n) : Act n
  | beside {n : ℕ} (p q : Act n) : Act n
  | room {n : ℕ} (p : Act n) (b : Fin (n + 1)) : Act (n + 1)
  | ask {n : ℕ} (p : Act n) (i : ℕ) (c : Fin n) : Act n

/-- One alternative: a process, performed move by move. -/
def way (p : Act n) (u : Process n) : Act n := u.foldl .move p

/-- Several alternatives performed together: they stand side by side. -/
def several (p : Act n) : CoherentSum n → Act n
  | [] => .run fun _ => []
  | [u] => way p u
  | u :: v :: S => (way p u).beside (several p (v :: S))

/-- The names of the questions that have been put. Names are natural numbers. -/
def ids : ∀ {n : ℕ}, Act n → Finset ℕ
  | _, .run _ => ∅
  | _, .move p _ => ids p
  | _, .beside p q => ids p ∪ ids q
  | _, .room p _ => ids p
  | _, .ask p i _ => insert i (ids p)

end Paper50.OneDrawing

namespace Paper50.InMarks

open Paper50.OneDrawing (Act way several ids)

variable {n : ℕ}

/-! ## The drawing of a run, and the calculus on rows -/

/-- One way: the set of questions answered yes on it, the strip at which it is, and its setting there. -/
@[ext] structure Way (n : ℕ) where
  yes : Finset ℕ
  strip : Fin n
  set : State
  deriving DecidableEq

/-- The way after one step at its strip. -/
def Way.next (w : Way n) : Way n := { w with set := Paper50.next w.set }

/-- A row: a list of ways, side by side. -/
abbrev Row (n : ℕ) : Type := List (Way n)

/-- **The calculus on rows.** Two rows are equal if they can be transformed into each other by the following rules. -/
inductive Calc : Row n → Row n → Prop
  | refl (a : Row n) : Calc a a
  | symm {a b : Row n} : Calc a b → Calc b a
  | trans {a b c : Row n} : Calc a b → Calc b c → Calc a c
  /-- Equals may be substituted for equals. -/
  | side {a b c d : Row n} : Calc a b → Calc c d → Calc (a ++ c) (b ++ d)
  /-- Ways that stand side by side have no order. -/
  | order (a b : Row n) : Calc (a ++ b) (b ++ a)
  /-- The law of crossing. Two steps at a strip cross both of its outputs, and two further steps cross them back. A
  way that is present is therefore unchanged when the same way is added in each of the four settings. -/
  | crossing (w : Way n) : Calc [w, w.next, w.next.next, w.next.next.next, w] [w]

/-- The action of a move on a way. -/
def moveWay : Move n → Way n → Way n
  | .step a, w => if w.strip = a then { w with set := next w.set } else w
  | .swap a b, w => { w with strip := Equiv.swap a b w.strip }

/-- The action of a further strip on a way: the strips are renumbered, and the new one carries no way. -/
def roomWay (b : Fin (n + 1)) (w : Way n) : Way (n + 1) := ⟨w.yes, b.succAbove w.strip, w.set⟩

/-- **A question**: whether it is at the strip `c`. The question is drawn on each way: yes is written on a way that is
at `c`. -/
def askWay (i : ℕ) (c : Fin n) (w : Way n) : Way n := if w.strip = c then { w with yes := insert i w.yes } else w

/-- The row of a run: its settings, strip by strip, with no answer written. -/
def row (M : Moments n) : Row n := (List.finRange n).flatMap fun c => (M c).map fun s => ⟨∅, c, s⟩

/-- **The drawing** of what is done and asked: a row of ways. -/
def draw : ∀ {n : ℕ}, Act n → Row n
  | _, .run M => row M
  | _, .move p m => (draw p).map (moveWay m)
  | _, .beside p q => draw p ++ draw q
  | _, .room p b => (draw p).map (roomWay b)
  | _, .ask p i c => (draw p).map (askWay i c)

/-- **One thing.** Two courses are one thing if they put the same questions and the calculus makes their rows equal.
-/
def SameDrawing (p q : Act n) : Prop := ids p = ids q ∧ Calc (draw p) (draw q)

/-! ## Courses -/

/-- A course: a run, followed by operations, further strips and questions, one after another. -/
inductive Course : ℕ → Type
  | run {n : ℕ} (M : Moments n) : Course n
  | ways {n : ℕ} (p : Course n) (S : CoherentSum n) : Course n
  | room {n : ℕ} (p : Course n) (b : Fin (n + 1)) : Course (n + 1)
  | ask {n : ℕ} (p : Course n) (k : ℕ) (c : Fin n) : Course n

/-- What a course does and asks. -/
def act : ∀ {n : ℕ}, Course n → Act n
  | _, .run M => .run M
  | _, .ways p S => several (act p) S
  | _, .room p b => (act p).room b
  | _, .ask p k c => (act p).ask k c

/-- A course is proper if each question has a name of its own and no operation loses anything. -/
def Proper : ∀ {n : ℕ}, Course n → Prop
  | _, .run _ => True
  | _, .ways p S => Proper p ∧ S ≠ [] ∧ S.NoLoss
  | _, .room p _ => Proper p
  | _, .ask p k _ => Proper p ∧ k ∉ ids (act p)

/-- `Later b q`: the course `q` results from the course `b` when more is done and asked afterwards. -/
inductive Later {n : ℕ} (b : Course n) : ∀ {m : ℕ}, Course m → Prop
  | now : Later b b
  | ways {m : ℕ} {q : Course m} (S : CoherentSum m) : Later b q → Later b (q.ways S)
  | room {m : ℕ} {q : Course m} (r : Fin (m + 1)) : Later b q → Later b (q.room r)
  | ask {m : ℕ} {q : Course m} (k : ℕ) (c : Fin m) : Later b q → Later b (q.ask k c)

/-! ## There is only one, and it is finite -/

section
variable {X : Type} (step : X → X) (start : X)

/-- The state after `t` steps of the occupant. -/
def at_time (t : ℕ) : X := step^[t] start

/-- The number of the first `T` times at which the state has the property `P`. -/
def moments (P : X → Bool) (T : ℕ) : ℕ := ((Finset.range T).filter fun t => P (at_time step start t) = true).card

end

/-- **The occupant.** It has finitely many states and one rule that leads from each state to the next. In each state a
course has been performed, and the page shows which of its questions were answered yes. -/
structure Occupant where
  X : Type
  finite : Finite X
  step : X → X
  start : X
  /-- The course that has been performed, as a whole, in this state. -/
  does : X → Σ n, Course n
  /-- The questions that were answered yes. -/
  page : X → Finset ℕ

namespace Occupant
variable (O : Occupant)

/-- The occupant has performed the course `p` in this state. Two courses that are one thing are not distinguished. -/
def Does (p : Course n) (x : O.X) : Prop := ∃ q : Course n, O.does x = ⟨n, q⟩ ∧ SameDrawing (act q) (act p)

/-- The occupant performs `p` again and again: at arbitrarily late times. -/
def Again (p : Course n) : Prop := ∀ T, ∃ s, T ≤ s ∧ O.Does p (at_time O.step O.start s)

open Classical in

/-- **How often.** Among the times at which the occupant performs `p`, the fraction at which question `i` is answered
yes tends to `r`. -/
def Comes (p : Course n) (i : ℕ) (r : ℝ) : Prop :=
  Tendsto (fun T : ℕ => (moments O.step O.start (fun x => decide (O.Does p x ∧ i ∈ O.page x)) T : ℝ) /
    moments O.step O.start (fun x => decide (O.Does p x)) T) atTop (𝓝 r)

end Occupant

/-- In this state the occupant performs a course that begins with `b` and that it performs again and again. -/
def Begins (O : Occupant) (b : Course n) (x : O.X) : Prop := ∃ (m : ℕ) (q : Course m), Later b q ∧ Proper q ∧ O.Again q ∧ O.Does q x

/-! ## The occupant is everything -/

/-- **The occupant is everything.** This structure is the full content of what is assumed about the occupant. -/
structure AsWritten (O : Occupant) : Prop where
  /-- A question that is put is answered, and the answers together are those of one way that is drawn. -/
  question : ∀ {n : ℕ} (p : Course n) x, Proper p → O.Does p x → ∃ w ∈ draw (act p), w.yes = O.page x
  /-- Nothing is left out: every state occurs again and again. -/
  every : ∀ x T, ∃ s, T ≤ s ∧ at_time O.step O.start s = x
  /-- How the occupant stands and what it does next are two aspects of it, and each goes with each. For every
  beginning `b` the states correspond one to one to the pairs of an element of `R` and an element of `N`. The element
  of `R` determines the answers that have been given to the questions of `b`. The element of `N` determines which
  continuation of `b` is performed. -/
  pairs : ∀ {n : ℕ} (b : Course n), ∃ (R N : Type) (_ : Finite R) (_ : Finite N) (e : {x // Begins O b x} ≃ R × N) (told : R → Finset ℕ),
    (∀ x, O.page x.1 ∩ ids (act b) = told (e x).1) ∧
    ∀ {m : ℕ} (q : Course m), Later b q → Proper q → ∃ D : N → Prop, ∀ x, O.Does q x.1 ↔ D (e x).2

end Paper50.InMarks

