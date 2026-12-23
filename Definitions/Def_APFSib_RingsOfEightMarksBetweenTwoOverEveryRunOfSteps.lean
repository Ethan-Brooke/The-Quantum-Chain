/-
name: APFSib_RingsOfEightMarksBetweenTwoOverEveryRunOfSteps
title: Rings of eight marks between two over every run of steps
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from one sentence (Closet sib/Research/P10_from_one_sentence_2026-12-23), 23 December 2026, 13:32, message 671; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Fed, bank, OfWhatStandsBetween, Five, sum5, mir, one5, back5, on5, five, Two, (an instance). Fed: given a form of how the two stand and nothing else. Five rings that go by one another, as a control.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_ARingThatFollowsAnyInputOfThePairAndTheMirrorAsATable
import Theorems.Thm_APFAuditor_If_rings_may_be_read_alike_when_turned_right_over_or_read_two_at_a_time_the_mirror_comes_in_though_every_total_agrees

set_option autoImplicit false

namespace APFSib.OneSentence

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFAuditor.Paths300 APFCalculus LawsOfForm

/-- **A.** A ring of eight marks between the two, over every run of steps of either. It is given the form `f` of how the two stand. It is
settled; it stays while the form is not crossed, and turns as the calculus says when a step crosses it. -/
structure Fed (f : Pair → Bool) (r : Hist → Marks) : Prop where
  settled : ∀ h, eightStep (f (pos h)) (r h) = r h
  step : ∀ b h, r (b :: h) = if f (pos (b :: h)) = f (pos h) then r h else (turn (f (pos h), r h)).2

variable {G : Type} [AddCommGroup G]

/-- the rings between them, as a family: which ring, and how it stands -/
def bank {n : ℕ} (r : Fin n → Hist → Marks) (h : Hist) : Family (Fin n) := ∑ i, {(i, outs (r i h))}

variable {V₀ V₁ : Type} [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]

/-- **A, with C said of the rings between.** What is read of one of the one's with one of the other's, after any run of steps of either, is
read of rings between them, each given how the two stand; and it is read of those rings by oriented multiplicity. -/
def OfWhatStandsBetween (J : Family V₀ → Family V₁ → G) : Prop :=
  ∀ k l, ∃ (n : ℕ) (f : Fin n → Pair → Bool) (r : Fin n → Hist → Marks) (F : Family (Fin n) → G), (∀ i, Fed (f i) (r i)) ∧ Adds F ∧
    ∀ h, F (bank r h) = J {(k, (pos h).1)} {(l, (pos h).2)}

/-- five rings -/
abbrev Five := Stand × Stand × Stand × Stand × Stand

def sum5 (c : Five) : GaussianInt := num c.1 + num c.2.1 + num c.2.2.1 + num c.2.2.2.1 + num c.2.2.2.2

/-- where the mirror stands -/
def mir (v : Pair) : Stand := on v.1 (v.2.2, v.2.1)

/-- One ring's step. `d` is where the five together stand, and `s` says that another ring there has stayed. Of those at `d` one stays and the
rest go on. The one behind `d` stays. All others go on. -/
def one5 (d : Stand) (s : Bool) (q : Stand) : Stand := if q = d then (if s then knock q else q) else if q = reverse (knock d) then q else knock q

def back5 (d : Stand) (c : Five) : Five :=
  (one5 d false c.1, one5 d (c.1 = d) c.2.1, one5 d (c.1 = d ∨ c.2.1 = d) c.2.2.1, one5 d (c.1 = d ∨ c.2.1 = d ∨ c.2.2.1 = d) c.2.2.2.1,
    one5 d (c.1 = d ∨ c.2.1 = d ∨ c.2.2.1 = d ∨ c.2.2.2.1 = d) c.2.2.2.2)

def on5 (c : Five) : Five := (knock c.1, knock c.2.1, knock c.2.2.1, knock c.2.2.2.1, knock c.2.2.2.2)

/-- how the five stand, after a run -/
def five : Hist → Five
  | [] => (rest, rest, (true, true), (true, false), (false, true))
  | true :: h => on5 (five h)
  | false :: h => back5 (mir (pos h)) (five h)

/-- two of them at `d`, and one at each of the other three -/
def Two (d : Stand) (c : Five) : Prop := ∀ q : Stand,
  (if c.1 = q then 1 else 0) + (if c.2.1 = q then 1 else 0) + (if c.2.2.1 = q then 1 else 0) + (if c.2.2.2.1 = q then 1 else 0) +
    (if c.2.2.2.2 = q then 1 else 0) = if q = d then 2 else 1

instance (d : Stand) (c : Five) : Decidable (Two d c) := by unfold Two; infer_instance

end APFSib.OneSentence
