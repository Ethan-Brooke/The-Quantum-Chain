/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import TheAssumptions
import AllTogether
import WhatStands

/-!
# Records

Paper 13 assumes four properties of records: a budget (R1), a smallest cost (R2), persistence (R3), and a way back from
every step that makes no record (R4). For the operations on strips they were proved in `Paper13.records_of_the_strips`.
This file examines them for an occupant of the foundation.

* `a_budget`: the number of questions answered yes on its page is bounded, since it has finitely many states (R1).
* `the_count_has_a_least_cost`: if the cost of a page is the number of questions answered yes on it, each of them costs one
  (R2). Nothing is said about energy.
* `what_is_written_stays`: during a course an answer that has been written remains, and nothing is added later to an
  earlier question (R3).
* `there_is_a_way_back`: every state is reached from every other (R4).
* `not_for_ever`: persistence over all steps of the occupant implies that its page never changes.
* `absent_again`: every state occurs again. An answer that is absent from the page in one state is therefore absent again at
  arbitrarily late times.
-/

set_option autoImplicit false

namespace OnThePage
open Paper50 Paper50.InMarks
open Paper50.OneDrawing (Act way several ids)
open Paper13 (Budget LeastCost Persistence Return Reached)

/-- One step of the occupant. -/
def steps (O : Occupant) (x y : O.X) : Prop := y = O.step x

/-- (R1). The number of questions answered yes on the page of a finite occupant is bounded. -/
theorem a_budget (O : Occupant) : ∃ C : ℝ, Budget (fun A : Finset ℕ => (A.card : ℝ)) O.page C := by
  have := O.finite
  have := Fintype.ofFinite O.X
  refine ⟨∑ x, ((O.page x).card : ℝ), fun x => ?_⟩
  exact Finset.single_le_sum (f := fun x => ((O.page x).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ x)

/-- (R2), if the cost is the number of questions answered yes. -/
theorem the_count_has_a_least_cost (C : ℝ) : LeastCost (fun A : Finset ℕ => (A.card : ℝ)) C 1 :=
  ⟨one_pos, fun A r h _ => by show (A.card : ℝ) + 1 ≤ ((insert r A).card : ℝ); rw [Finset.card_insert_of_notMem h]; push_cast; exact le_rfl⟩

theorem all_reached {O : Occupant} (W : AsWritten O) (x y : O.X) : Reached (steps O) x y := by
  obtain ⟨t, -, ht⟩ := W.every x 0
  obtain ⟨s, hs, e⟩ := W.every y t
  have go : ∀ k (v : O.X), Reached (steps O) v (O.step^[k] v) := fun k => by
    induction k with
    | zero => exact fun v => Relation.ReflTransGen.refl
    | succ k ih => exact fun v => Relation.ReflTransGen.head rfl (by rw [Function.iterate_succ_apply]; exact ih _)
  have k : O.step^[s - t] x = y := by rw [← ht, at_time, ← Function.iterate_add_apply, Nat.sub_add_cancel hs]; exact e
  exact k ▸ go _ x

/-- (R4). There is a way back from every step. -/
theorem there_is_a_way_back {O : Occupant} (W : AsWritten O) : Return (steps O) O.page := fun x y _ _ => all_reached W y x

/-- **Persistence over all steps requires a constant page.** If no step of the occupant removes an answer from its
page, the page never changes. -/
theorem not_for_ever {O : Occupant} (W : AsWritten O) (h : Persistence (steps O) O.page) (x y : O.X) : O.page x = O.page y := by
  have up : ∀ {u v : O.X}, Reached (steps O) u v → O.page u ⊆ O.page v := fun r => by
    induction r with
    | refl => exact Finset.Subset.refl _
    | tail _ s ih => exact ih.trans (h _ _ s)
  exact Finset.Subset.antisymm (up (all_reached W x y)) (up (all_reached W y x))

/-- **A record that was made is not kept forever.** An answer that is absent from the page in one state is absent
again at arbitrarily late times. -/
theorem absent_again {O : Occupant} (W : AsWritten O) {x : O.X} {i : ℕ} (h : i ∉ O.page x) (T : ℕ) :
    ∃ s, T ≤ s ∧ i ∉ O.page (at_time O.step O.start s) := by
  obtain ⟨s, hs, e⟩ := W.every x T
  exact ⟨s, hs, by rw [e]; exact h⟩

/-! ## Persistence during a course -/

variable {n m : ℕ}

theorem yes_of_several {p : Act n} : ∀ (S : CoherentSum n), ∀ w ∈ draw (several p S), ∃ w0 ∈ draw p, w0.yes = w.yes
  | [] => fun w h => by simp [several, draw, row] at h
  | [u] => fun w h => by
    rw [several, draw_way] at h
    obtain ⟨w0, h0, rfl⟩ := List.mem_map.1 h
    exact ⟨w0, h0, (goes_yes u w0).symm⟩
  | u :: v :: S => fun w h => by
    rw [several, draw] at h
    rcases List.mem_append.1 h with h | h
    · rw [draw_way] at h
      obtain ⟨w0, h0, rfl⟩ := List.mem_map.1 h
      exact ⟨w0, h0, (goes_yes u w0).symm⟩
    · exact yes_of_several (v :: S) w h

/-- **(R3), during a course.** Each way of a continued course continues one way of the earlier course. The answers
written on that way remain, and to the earlier questions nothing has been added. -/
theorem what_is_written_stays {b : Course n} {q : Course m} (h : Later b q) : Proper q → ids (act b) ⊆ ids (act q) ∧
    ∀ w ∈ draw (act q), ∃ w0 ∈ draw (act b), w0.yes ⊆ w.yes ∧ w.yes ∩ ids (act b) = w0.yes := by
  induction h with
  | now => exact fun _ => ⟨Finset.Subset.refl _, fun w hw => ⟨w, hw, Finset.Subset.refl _, Finset.inter_eq_left.2 (yes_in _ w hw)⟩⟩
  | ways S _ ih =>
    rintro ⟨p, ne, -⟩
    obtain ⟨i, k⟩ := ih p
    refine ⟨by rw [act, OneDrawing.ids_several _ ne]; exact i, fun w hw => ?_⟩
    obtain ⟨w1, h1, e⟩ := yes_of_several S w hw
    rw [← e]; exact k w1 h1
  | room r _ ih =>
    intro p
    obtain ⟨i, k⟩ := ih p
    refine ⟨i, fun w hw => ?_⟩
    obtain ⟨w1, h1, rfl⟩ := List.mem_map.1 hw
    exact k w1 h1
  | ask j c _ ih =>
    rintro ⟨p, new⟩
    obtain ⟨i, k⟩ := ih p
    refine ⟨i.trans (Finset.subset_insert _ _), fun w hw => ?_⟩
    obtain ⟨w1, h1, rfl⟩ := List.mem_map.1 hw
    obtain ⟨w0, h0, s, e⟩ := k w1 h1
    refine ⟨w0, h0, ?_, ?_⟩
    · unfold askWay; split_ifs
      · exact s.trans (Finset.subset_insert _ _)
      · exact s
    · unfold askWay; split_ifs
      · rw [Finset.insert_inter_of_notMem fun hj => new (i hj), e]
      · exact e

/-- The same for the page of an occupant: its answers to the earlier questions are those of one way of the earlier
course. -/
theorem its_page_keeps_them {O : Occupant} (W : AsWritten O) {b : Course n} {q : Course m} (h : Later b q) (p : Proper q) {x : O.X} (d : O.Does q x) :
    ∃ w0 ∈ draw (act b), w0.yes ⊆ O.page x ∧ O.page x ∩ ids (act b) = w0.yes := by
  obtain ⟨w, hw, e⟩ := W.question q x p d
  rw [← e]; exact (what_is_written_stays h p).2 w hw

end OnThePage

#print axioms OnThePage.not_for_ever
#print axioms OnThePage.what_is_written_stays
#print axioms OnThePage.its_page_keeps_them
#print axioms OnThePage.a_budget
#print axioms OnThePage.the_count_has_a_least_cost
#print axioms OnThePage.there_is_a_way_back
