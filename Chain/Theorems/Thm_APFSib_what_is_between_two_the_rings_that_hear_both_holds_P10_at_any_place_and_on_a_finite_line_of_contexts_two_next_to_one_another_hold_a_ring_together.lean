/-
name: APFSib_what_is_between_two_the_rings_that_hear_both_holds_P10_at_any_place_and_on_a_finite_line_of_contexts_two_next_to_one_another_hold_a_ring_together
title: What is between two, the rings that hear both, holds P10 at any place, and on a finite line of contexts two next to one another hold a ring together
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from "both are there", Closet c4acdf87d, 23 December 2026, on the author's words to him of 10:05 to 10:14; research, carried under record 196. Definitions are placed apart from theorems. No
 statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. P10_of_what_is_between, only_what_is_between: of the rings that hear both, both sentences hold at any place, and of no other held ring.
 2. to_speak_with_each_is_not_enough, somewhere_they_hold_one_ring, with_no_bound_they_need_never_meet: with room for finitely many contexts in between, two neighbours hold a ring together; with no bound they need not.
 3. each_keeps_its_own_and_the_pair_is_between: a place of eight rings with all of it.
note: Sib has set this page aside as an account of P10: it lets each of the two keep a definite state of its own beside the pair, which physics denies. It is kept for its theorems. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheRingsBetweenTwoThatHearBoth
import Theorems.Thm_APFSib_if_every_ring_at_a_place_of_two_is_held_and_none_is_ones_alone_each_sits_at_a_way_of_the_one_with_a_way_of_the_other_and_a_turn_of_either_is_one_act_and_it_is_pairOf
import Definitions.Def_APFSib_APlaceOfTwoWhoseRingsAreAtAWayOfEachOrOfNone

set_option autoImplicit false

namespace APFSib.Between

open APFSib.Everybodys APFSib.WhoseRing

variable {m n : ℕ} {Ring : Type}

/-- **1. Of what is between, both sentences of P10 hold, at any place whatever.** The one's own contexts may be there, the other's own,
and nobody's. Nothing is asked of them. -/
theorem P10_of_what_is_between (P : Place m n Ring) [Fintype {r // HearsBoth P r}] (v : {r // HearsBoth P r} → ZMod 4) :
    (∀ r, ∃! p : Fin m × Fin n, (between P).first r = some p.1 ∧ (between P).second r = some p.2) ∧
    (∃ (x : Fin m → Fin m → GaussianInt) (y : Fin m → Fin n → GaussianInt), ∀ i j, reads (between P) v i j = ∑ k, x k i * y k j) ∧
    (between P).step₁ v = (between P).step₂ v ∧
    (∀ i j, reads (between P) ((between P).step₁ v) i j = I * reads (between P) v i j) ∧
    ∀ i j, reads (between P) ((between P).step₂ v) i j = I * reads (between P) v i j :=
  P10_from_both_there (between P) (fun r => r.2) v

/-- **2. And it is the only part of the place of which that can be said.** A held ring takes the same step from either exactly when it
hears both. So the two contexts side by side are told apart, and what is between them is not. -/
theorem only_what_is_between (P : Place m n Ring) (r : Ring) (held : (P.first r).isSome ∨ (P.second r).isSome) :
    (∀ v, P.step₁ v r = P.step₂ v r) ↔ HearsBoth P r := by
  have one : (1 : ZMod 4) ≠ 0 := by decide
  unfold HearsBoth Place.step₁ Place.step₂
  constructor
  · intro e
    have := e fun _ => 0
    revert this held
    cases (P.first r).isSome <;> cases (P.second r).isSome <;> simp [after, one, one.symm]
  · rintro ⟨a, b⟩ v
    simp [after, a, b]

/-- **3. "It speaks with each" is not enough.** A context of two rings, one that hears the first and one that hears the second. It speaks
with each, and no ring of it hears both: it is the two side by side once more. -/
theorem to_speak_with_each_is_not_enough : ∃ P : Place 1 1 (Fin 2),
    (∃ r, (P.first r).isSome) ∧ (∃ r, (P.second r).isSome) ∧ ∀ r, ¬ HearsBoth P r := by
  refine ⟨⟨fun r => if r = 0 then some 0 else none, fun r => if r = 1 then some 0 else none⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, fun r h => ?_⟩
  obtain ⟨a, b⟩ := h
  revert a b
  fin_cases r <;> simp

/-- **4. But it cannot go on for ever.** Set the contexts in a line, from the one's own to the other's own. Say that of any two of them
either there is a ring that both hold, or there is another between them. There is room for finitely many. Then the one's own context
holds a ring together with the next in the line, and so all along the line. -/
theorem somewhere_they_hold_one_ring {Ctx : Type} [LinearOrder Ctx] [Finite Ctx] (Shares : Ctx → Ctx → Prop)
    (talk : ∀ a b, a < b → Shares a b ∨ ∃ c, a < c ∧ c < b) {a b : Ctx} (h : a < b) :
    (∃ c, a < c ∧ c ≤ b ∧ Shares a c) ∧ ∀ c d, c ⋖ d → Shares c d := by
  have next : ∀ c d, c ⋖ d → Shares c d := fun c d k => (talk c d k.lt).resolve_right fun ⟨e, x, y⟩ => k.2 x y
  obtain ⟨c, k, l⟩ := exists_covBy_le_of_lt h
  exact ⟨⟨c, k.lt, l, next a c k⟩, next⟩

/-- **5. With no end of room it can go on for ever.** On the rationals there is always another between, and no two hold a ring. So it is
the bound on room that brings the two together. -/
theorem with_no_bound_they_need_never_meet : ∀ a b : ℚ, a < b → False ∨ ∃ c, a < c ∧ c < b :=
  fun _ _ h => Or.inr (exists_between h)

theorem each_keeps_its_own_and_the_pair_is_between :
    (∀ i, ¬ HearsBoth whole (Sum.inl i)) ∧ (∀ j, ¬ HearsBoth whole (Sum.inr (Sum.inl j))) ∧
    (∀ p, HearsBoth whole (Sum.inr (Sum.inr p))) ∧ ¬ whole.BothThere ∧ Fintype.card (Fin 2 ⊕ Fin 2 ⊕ Fin 2 × Fin 2) = 8 := by
  refine ⟨fun i h => ?_, fun j h => ?_, fun p => ⟨rfl, rfl⟩, fun h => ?_, by simp⟩
  · exact absurd h.2 (by simp [whole])
  · exact absurd h.1 (by simp [whole])
  · exact absurd (h (Sum.inl 0)).2 (by simp [whole])

end APFSib.Between
