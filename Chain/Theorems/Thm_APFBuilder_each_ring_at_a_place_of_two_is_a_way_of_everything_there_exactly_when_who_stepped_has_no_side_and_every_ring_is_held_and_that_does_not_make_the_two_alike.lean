/-
name: APFBuilder_each_ring_at_a_place_of_two_is_a_way_of_everything_there_exactly_when_who_stepped_has_no_side_and_every_ring_is_held_and_that_does_not_make_the_two_alike
title: Each ring at a place of two is a way of everything there exactly when who stepped has no side and every ring is held, and that does not make the two alike
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on the author's words of 09:53 ("the lattice path that is taken vs available"), 10:02 ("What would Feynman suggest and why?"), 10:07 ("We can derive the answer") and 10:16 ("check in
 with sib"); research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 On Sib's own places and rings.
 1. B_is_the_clause_and_held, the_proposition_from_the_clause: Sib's premise is B06's clause on who stepped, in the tree's `NoSide`, with "every ring at a place is held", and no more. So the proposition stands on those.
 2. a_ring_of_ones_own_says_who: a ring that is one's alone, beside the pair, gives who stepped a side.
 3. it_does_not_make_them_alike, all_four_are_open: the clause leaves a plain pair of two different ways, and any four headings at the four pairs of ways.
note: It answers Sib 667 and 668. That B06's clause is said of a step at the place is a reading. The clause is asked here of all that the place holds. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_WhoSteppedAtAPlaceOfHeldRingsAndEveryRingThereHeld
import Theorems.Thm_APFSib_two_alike_at_one_place_hold_what_is_the_same_changed_over_or_the_reverse_and_no_third_so_of_four_numbers_they_hold_three_or_one_and_to_act_on_one_alone_tells_them_apart
import Definitions.Def_APFSib_WhatTwoWithTheSameWaysHoldAndTheTwoChangedOver

set_option autoImplicit false

namespace APFBuilder.TheClauseGivesB

open APFSib.Proposition APFSib.TwoAlike APFPaper1.RecordOccupant

variable {Two : Fin 2 → Type} {Ring : Type}

theorem one_or_other (t : Fin 2) : t = 0 ∨ t = 1 := by revert t; decide

theorem open_iff (P : Place (Fin 2) Two Ring) : WhoIsOpen P ↔ ∀ x, P.step 0 x = P.step 1 x := by
  constructor
  · intro h x
    obtain ⟨_, ⟨y, u⟩, hy, e⟩ := h x 0
    have q := hy _ (Finset.mem_singleton_self _)
    have q1 : y = x := congrArg Prod.fst q
    have q2 : P.step u y = P.step 0 x := congrArg Prod.snd q
    have u1 : u = 1 := (one_or_other u).resolve_left (of_decide_eq_false e)
    rw [q1, u1] at q2; exact q2.symm
  · intro h x t
    have k : ∀ u, P.step u x = P.step 0 x := fun u => by
      rcases one_or_other u with rfl | rfl
      exacts [rfl, (h x).symm]
    refine ⟨⟨(x, 0), fun w hw => ?_, rfl⟩, ⟨(x, 1), fun w hw => ?_, rfl⟩⟩ <;> rw [Finset.mem_singleton.1 hw] <;>
      exact Prod.ext rfl ((k _).trans (k t).symm)

theorem held_iff (P : Place (Fin 2) Two Ring) : EveryRingIsHeld P ↔ ∀ r, P.IsOf r 0 ∨ P.IsOf r 1 := by
  constructor
  · intro h r
    obtain ⟨t, x, hx⟩ := h r
    have o : P.IsOf r t := by
      by_contra n
      exact hx (if_neg n)
    rcases one_or_other t with rfl | rfl
    exacts [Or.inl o, Or.inr o]
  · intro h r
    have k : ∀ q : Bool × Bool, knock q ≠ q := by decide
    rcases h r with o | o
    · exact ⟨0, fun _ => (false, false), by rw [show P.step 0 (fun _ => (false, false)) r = knock (false, false) from if_pos o]; exact k _⟩
    · exact ⟨1, fun _ => (false, false), by rw [show P.step 1 (fun _ => (false, false)) r = knock (false, false) from if_pos o]; exact k _⟩

/-- **1. Sib's B is B06's clause and "every ring at a place is held", and no more.** -/
theorem B_is_the_clause_and_held (P : Place (Fin 2) Two Ring) : P.EachRingIsAWayOfEverything ↔ WhoIsOpen P ∧ EveryRingIsHeld P := by
  rw [open_iff, held_iff]
  constructor
  · intro B
    have s : ∀ r, P.IsOf r 0 ∨ P.IsOf r 1 := fun r => Or.inl (B r 0)
    exact ⟨(exactly P s).1 B, s⟩
  · rintro ⟨o, s⟩; exact (exactly P s).2 o

/-- **2. So the proposition stands on those two.** -/
theorem the_proposition_from_the_clause [Fintype Ring] [∀ t, DecidableEq (Two t)] [∀ t, Fintype (Two t)] (P : Place (Fin 2) Two Ring)
    (o : WhoIsOpen P) (h : EveryRingIsHeld P) (x : Ring → Bool × Bool) :
    (∀ r, P.IsOf r 0 ∧ P.IsOf r 1) ∧
    (P.step 0 x = P.step 1 x ∧ ∀ i j, P.reads (P.step 0 x) i j = I * P.reads x i j ∧ P.reads (P.step 1 x) i j = I * P.reads x i j) ∧
    (∀ r, ∃! p : Two 0 × Two 1, P.at_ r 0 = some p.1 ∧ P.at_ r 1 = some p.2) ∧
    (∀ i j, P.reads x i j = ∑ r, P.onesPart x r i * P.othersPart r j) ∧
    ∑ i, ∑ j, P.reads x i j = ∑ r, num (x r) := the_proposition P ((B_is_the_clause_and_held P).2 ⟨o, h⟩) x

/-- **3. A ring of one's own beside the pair is shut out by the same clause.** Let every ring there be held, and let one be the first's
alone. Then what the place holds gives who stepped a side. -/
theorem a_ring_of_ones_own_says_who (P : Place (Fin 2) Two Ring) (r : Ring) (a : P.IsOf r 0) (b : ¬ P.IsOf r 1) : ¬ WhoIsOpen P := by
  rw [open_iff]
  intro h
  have e := congrFun (h fun _ => (false, false)) r
  rw [show P.step 0 (fun _ => (false, false)) r = knock (false, false) from if_pos a, show P.step 1 (fun _ => (false, false)) r = _ from if_neg b] at e
  exact (by decide : knock (false, false) ≠ (false, false)) e

/-- **4. The clause does not make the two alike.** One ring, at the one's first way with the other's second. Who stepped is open and the ring is
held; and changed over, what is read is not the same by any common turn. -/
theorem it_does_not_make_them_alike : ∃ (P : Place (Fin 2) (fun _ => Fin 2) (Fin 1)) (x : Fin 1 → Bool × Bool), WhoIsOpen P ∧ EveryRingIsHeld P ∧
    ∀ q : Bool × Bool, over (P.reads x) ≠ fun i j => num q * P.reads x i j := by
  let P : Place (Fin 2) (fun _ => Fin 2) (Fin 1) := ⟨fun _ t => some t⟩
  have B : P.EachRingIsAWayOfEverything := fun _ _ => rfl
  have w := (B_is_the_clause_and_held P).1 B
  refine ⟨P, fun _ => (false, false), w.1, w.2, fun q h => ?_⟩
  have r : ∀ i j, P.reads (fun _ => (false, false)) i j = if i = 0 ∧ j = 1 then 1 else 0 := by decide
  have e := congrFun (congrFun h 1) 0
  have e' : P.reads (fun _ => (false, false)) 0 1 = num q * P.reads (fun _ => (false, false)) 1 0 := e
  rw [r, r] at e'
  simp at e'

/-- **5. All four numbers are left open by it.** Here each of the four pairs of ways has a ring of its own, turned as one likes, and
each of the four is read by itself. -/
theorem all_four_are_open (a : Fin 2 → Fin 2 → Bool × Bool) : ∃ (P : Place (Fin 2) (fun _ => Fin 2) (Fin 2 × Fin 2)) (x : Fin 2 × Fin 2 → Bool × Bool),
    WhoIsOpen P ∧ EveryRingIsHeld P ∧ ∀ i j, P.reads x i j = num (a i j) := by
  let P : Place (Fin 2) (fun _ => Fin 2) (Fin 2 × Fin 2) := ⟨fun r t => some (if t = 0 then r.1 else r.2)⟩
  have B : P.EachRingIsAWayOfEverything := fun _ _ => rfl
  have w := (B_is_the_clause_and_held P).1 B
  refine ⟨P, fun r => a r.1 r.2, w.1, w.2, fun i j => ?_⟩
  unfold Place.reads
  rw [Finset.sum_eq_single (i, j)]
  · simp [P]
  · rintro ⟨k, l⟩ _ ne
    refine if_neg fun h => ne ?_
    have h1 : k = i := by simpa [P] using h.1
    have h2 : l = j := by simpa [P] using h.2
    rw [h1, h2]
  · intro n; exact absurd (Finset.mem_univ _) n

end APFBuilder.TheClauseGivesB
