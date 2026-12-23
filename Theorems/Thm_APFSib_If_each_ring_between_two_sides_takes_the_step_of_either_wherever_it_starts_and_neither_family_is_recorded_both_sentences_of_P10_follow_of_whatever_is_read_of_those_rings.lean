/-
name: APFSib_If_each_ring_between_two_sides_takes_the_step_of_either_wherever_it_starts_and_neither_family_is_recorded_both_sentences_of_P10_follow_of_whatever_is_read_of_those_rings
title: If each ring between two sides takes the step of either wherever it starts, and neither family is recorded, both sentences of P10 follow of whatever is read of those rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 in one place (Closet sib/Research/P10_in_one_place_2026-12-23), 23 December 2026, 15:16. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. from_its_start: such a ring stands as many quarters on from its start as the two have gone.
 2. a_turn_of_either: the second sentence, of the rings themselves.
 3. pairs_and_nothing_more: the first sentence, for one family with another. Nothing is asked to add.
 4. no_mirror: one step back for either side is ruled out.
note: That a ring takes the step of either side is a premise here, from records 245, 247, 248 and 263 as said of the two sides, or from row 5182. The author's words of 15:05 and 15:15 on the two sides are his meaning, not an install and not numbered.
 That such a ring is there on an actual run is not shown. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheMarksOnTheRingsBetweenTwoSides
import Theorems.Thm_APFSib_A_step_of_a_side_is_one_step_of_the_ring_between_and_the_own_step_of_the_one_turns_it_right_over_and_held_along_that_step_both_sides_go_the_same_way_round
import Definitions.Def_APFSib_ARingBetweenTwoSidesAndAStepOfASide

set_option autoImplicit false

namespace APFSib.InOnePlace

open APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.Nowhere APFSib.BothWays

variable {V₀ V₁ X : Type} [DecidableEq V₀] [DecidableEq V₁]

/-- **1. A ring that takes the step of either side** stands as many quarters on from its start as the two have gone. -/
theorem from_its_start (z : Between) (h : OfTheSides z) (x y : Stand) : z x y = on (on x y) (z rest rest) := by
  have key : ∀ (P : Stand → Prop), P rest → (∀ y, P y → P (APFSib.Proposition.knock y)) → ∀ y, P y := by
    rintro P p k ⟨a, b⟩
    cases a <;> cases b
    · exact p
    · exact k _ (k _ (k _ p))
    · exact k _ p
    · exact k _ (k _ p)
  have o₁ : ∀ x y c : Stand, on (on (APFSib.Proposition.knock x) y) c = APFSib.Proposition.knock (on (on x y) c) := by decide
  have o₂ : ∀ y c : Stand, on (on rest (APFSib.Proposition.knock y)) c = APFSib.Proposition.knock (on (on rest y) c) := by decide
  refine key (fun x => z x y = on (on x y) (z rest rest)) ?_ (fun x e => ?_) x
  · refine key (fun y => z rest y = on (on rest y) (z rest rest)) ?_ (fun y e => ?_) y
    · generalize z rest rest = c; revert c; decide
    · show z rest (APFSib.Proposition.knock y) = _; rw [h.2, e, o₂]
  · show z (APFSib.Proposition.knock x) y = _; rw [h.1, e, o₁]

omit [DecidableEq V₀] [DecidableEq V₁] in
/-- **2. P10's second sentence,** of the rings themselves: a turn of either is the same turn of all that they hold together. Nothing is asked of
who reads it, or how. -/
theorem a_turn_of_either (z : V₀ → V₁ → Between) (h : ∀ k l, OfTheSides (z k l)) (s : Family V₀) (t : Family V₁) :
    onTheRings z (stepped s) t = onTheRings z s (stepped t) := by
  have e : ∀ (s : Family V₀) (t : Family V₁), onTheRings z s t = (together s t).map fun m => (m.1, on m.2 (z m.1.1 m.1.2 rest rest)) := fun s t => by
    rw [onTheRings, together, Multiset.map_map]
    exact Multiset.map_congr rfl fun p _ => by simp only [Function.comp]; rw [from_its_start _ (h _ _)]
  rw [e, e, one_turn]

/-- **3. P10's first sentence,** for whatever is read. If neither family is recorded, then what is read of the two together goes by the pairs of
their two numbers, and by nothing more. -/
theorem pairs_and_nothing_more [Fintype V₀] (z : V₀ → V₁ → Between) (h : ∀ k l, OfTheSides (z k l)) (R : Family (V₀ × V₁) → X)
    (a : ∀ t, OnlyThrough fun s => R (onTheRings z s t)) (b : ∀ s, OnlyThrough fun t => R (onTheRings z s t)) (s s' : Family V₀) (t t' : Family V₁)
    (e : ∀ k l, number s k * number t l = number s' k * number t' l) : R (onTheRings z s t) = R (onTheRings z s' t') := by
  have q : ∀ (s : Family V₀) (t : Family V₁), onTheRings z s t = (together s t).map fun m => (m.1, on m.2 (z m.1.1 m.1.2 rest rest)) := fun s t => by
    rw [onTheRings, together, Multiset.map_map]
    exact Multiset.map_congr rfl fun p _ => by simp only [Function.comp]; rw [from_its_start _ (h _ _)]
  simp only [q] at a b ⊢
  exact from_each_alone (fun P => R (P.map fun m => (m.1, on m.2 (z m.1.1 m.1.2 rest rest)))) a b s s' t t' e

/-- **4. The mirror is no such ring,** and neither is one that keeps both turns apart: one step back for either side is ruled out. -/
theorem no_mirror (z : Between) (h : OfTheSides z) : ¬ ∃ x y, z x (APFSib.Proposition.knock y) = APFSib.Proposition.knock (reverse (z x y)) := by
  rintro ⟨x, y, e⟩
  rw [h.2] at e
  have d : ∀ q : Stand, APFSib.Proposition.knock q ≠ APFSib.Proposition.knock (reverse q) := by decide
  exact d _ e

end APFSib.InOnePlace
