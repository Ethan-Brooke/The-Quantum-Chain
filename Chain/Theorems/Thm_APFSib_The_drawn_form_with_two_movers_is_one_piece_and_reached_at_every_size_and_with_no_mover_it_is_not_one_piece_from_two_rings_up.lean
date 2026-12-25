/-
name: APFSib_The_drawn_form_with_two_movers_is_one_piece_and_reached_at_every_size_and_with_no_mover_it_is_not_one_piece_from_two_rings_up
title: The drawn form with two movers is one piece and reached at every size and with no mover it is not one piece from two rings up
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Both conditions are met by the drawn form, and each is needed. Steps that are not holds do no harm.
 Proved here: drawn_run, drawn_reads, every_run_there_is_a_hold, every_run_is_had, the_drawn_form_meets_them, own_knocks_reach_every_reading, rings_with_no_mover_are_not_one_piece, more_steps_do_no_harm.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheFormDrawnInMarksAsAContext
import Theorems.Thm_APFSib_On_any_context_whatever_it_is_made_of_the_ends_hold_with_its_own_holds_exactly_when_it_is_one_piece_and_every_reading_can_be_reached
import Theorems.Thm_APFSib_In_any_context_that_is_one_piece_and_reached_its_two_members_compose_as_the_tree_has_it_with_the_holds_of_the_context_alone
import Theorems.Thm_APFSib_On_the_form_drawn_in_marks_the_runs_of_crossings_do_to_the_outputs_just_what_record_193_says_holds_do_and_two_movers_reach_every_exchange_of_rings
import Theorems.Thm_APFSib_K1_to_K5_and_the_closing_theorem_hold_on_the_occupant_whose_rings_and_movers_are_both_drawn_in_marks_and_whose_every_hold_is_a_run_of_crossings
import Definitions.Def_APFSib_AContextWithStatesRingsThatAreReadAndStepsAndItsHoldsAndWhenItIsOnePieceAndReached
import Definitions.Def_APFSib_TwoMembersOfAnyOneContextTogetherWithItsOwnHolds
import Definitions.Def_APFSib_WhatADrawnFormReadsAndTheRingMovesARunOfCrossingsMakesOnItWithTheTwoMovers
import Definitions.Def_APFSib_TheOccupantWhoseEveryHoldIsARunOfCrossingsOfOneFormDrawnInMarksStartedSettled

set_option autoImplicit false

namespace APFSib.EveryContext

open APFSib.TheMoverDrawn APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K1Experiments Matrix

open APFSib.K2OnTheOccupant (holdsOf a_run_does_what_its_matrix_does)

variable {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N))

theorem drawn_run (u : List (Name N m)) (x : (drawn τ).X) : ((drawn τ).run u x).1 = TheMoverDrawn.run τ u x.1 := by
  induction u generalizing x with
  | nil => rfl
  | cons ℓ u ih =>
    have a : (drawn τ).run (ℓ :: u) x = (drawn τ).run u ((drawn τ).does ℓ x) := List.foldl_cons ..
    exact (congrArg Subtype.val a).trans ((ih _).trans (run_cons τ ℓ u x.1).symm)

theorem drawn_reads (u : List (Name N m)) (x : (drawn τ).X) : (drawn τ).reads ((drawn τ).run u x) = TheMoverDrawn.reads (TheMoverDrawn.run τ u x.1) :=
  congrArg TheMoverDrawn.reads (drawn_run τ u x)

theorem every_run_there_is_a_hold (u : List (Name N m)) : IsHold (drawn τ) ((drawn τ).run u) := by
  obtain ⟨H, h⟩ := every_run_of_crossings_is_a_hold τ u
  exact what_rearranges_is_a_hold (drawn τ) H fun x => (drawn_reads τ u x).trans (h x.1 x.2)

/-- with movers that reach every exchange, every run of K2 is had -/
theorem every_run_is_had (gen : Subgroup.closure (Set.range τ) = ⊤) (w : List (RMove N)) : w ∈ holdsIn (drawn τ) := by
  have list : ∀ l : List (Hold N), ∃ u : List (Name N m), ∀ x, Settled τ x → TheMoverDrawn.reads (TheMoverDrawn.run τ u x) = doneTo l (TheMoverDrawn.reads x) := fun l => by
    induction l with
    | nil => exact ⟨[], fun _ _ => rfl⟩
    | cons h l ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := every_hold_is_a_run_of_crossings τ gen h
      exact ⟨v ++ u, fun x hx => by rw [run_append, hu _ (a_run_leaves_it_settled τ v hx), hv x hx]; rfl⟩
  obtain ⟨u, hu⟩ := list (holdsOf w)
  exact ⟨u, every_run_there_is_a_hold τ u, fun x => (drawn_reads τ u x).trans (hu x.1 x.2)⟩

/-- **Both conditions are met,** and the common knock is a hold, for any number of rings: the drawn form with two movers. -/
theorem the_drawn_form_meets_them (g : ℕ) : OnePiece (holdsIn (drawn (twoMovers g))) ∧ Reached (holdsIn (drawn (twoMovers g))) ∧
    ∃ w ∈ holdsIn (drawn (twoMovers g)), ract w = Complex.I • 1 := by
  have all := every_run_is_had (twoMovers g) (two_movers_reach_every_exchange g)
  refine ⟨spanning_makes_one_piece ?_, fun o => ?_, APFSib.FewerMoves.round (g + 1) 1, all _, by rw [APFSib.FewerMoves.round_num, pow_one]⟩
  · have top := (APFSib.FewerMoves.all_the_matrices_exactly_when_none_is_stuck (n := g + 1) (G := ⊤)).2 fun i j => ⟨Equiv.swap i j, trivial, Equiv.swap_apply_left i j⟩
    rw [eq_top_iff, ← top]
    exact Submodule.span_mono (Set.image_mono fun w _ => all w)
  · obtain ⟨b, hb⟩ := APFSib.K2FixedClose.every_reading_is_prepared_by_a_run o
    exact ⟨b, all b, hb⟩

/-- rings side by side, movers or none, reach every reading by their own knocks -/
theorem own_knocks_reach_every_reading : Reached (holdsIn (drawn τ)) := fun o => by
  have far : ∀ p : Out, ∃ e : ℕ, on^[e] (true, true) = p := by
    intro ⟨a, b⟩
    cases a <;> cases b
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨0, rfl⟩
  choose e he using fun r => far (o (r, false), o (r, true))
  obtain ⟨u, hu⟩ := knocks_run τ e
  obtain ⟨w, hw, h⟩ := every_hold_is_among_them (drawn τ) u (every_run_there_is_a_hold τ u)
  let x : (drawn τ).X := ⟨rest τ fun _ => (true, true), a_rest_is_settled τ _⟩
  have r : (drawn τ).reads x = fun _ => true := (reads_rest τ _).trans (by funext ⟨a, b⟩; cases b <;> rfl)
  have l : TheMoverDrawn.reads (TheMoverDrawn.run τ u x.1) = asOuts (runs τ u fun _ => (true, true)) := reads_run τ u (a_rest_is_settled τ _)
  refine ⟨w, hw, ?_⟩
  have := h x
  rw [r] at this
  rw [← this]
  refine (drawn_reads τ u x).trans (l.trans ?_)
  rw [hu]; funext ⟨a, b⟩; simp only [asOuts, he]; cases b <;> rfl

/-- **One piece is needed, and is not had for nothing.** Rings side by side with no mover: any reading can be reached (`own_knocks_reach_every_reading`), and from two
rings up they are not one piece. -/
theorem rings_with_no_mover_are_not_one_piece (g : ℕ) (τ : Fin 0 → Equiv.Perm (Fin (g + 2))) : ¬ OnePiece (holdsIn (drawn τ)) := fun op => by
  have alone : ∀ (u : List (Name (g + 2) 0)) (p p' : Fin (g + 2) → Out) (r : Fin (g + 2)), p r = p' r → runs τ u p r = runs τ u p' r := fun u => by
    induction u with
    | nil => exact fun p p' r e => e
    | cons ℓ u ih =>
      intro p p' r e
      refine ih _ _ r ?_
      cases ℓ with
      | inl r₀ =>
        show Function.update p r₀ _ r = Function.update p' r₀ _ r
        by_cases h : r = r₀
        · subst h; simp [e]
        · simp [h, e]
      | inr j => exact j.elim0
  have diag : ∀ w ∈ holdsIn (drawn τ), ∀ a b, a ≠ b → ract w a b = 0 := fun w ⟨u, _, hu⟩ a b ab => by
    obtain ⟨σ, e, h⟩ := APFSib.FewerMoves.run_form w
    by_cases hs : b = σ a
    · exfalso
      have go : ∀ p : Fin (g + 2) → Out, asOuts (runs τ u p) = doneTo (holdsOf w) (asOuts p) := fun p => by
        let x : (drawn τ).X := ⟨rest τ p, a_rest_is_settled τ p⟩
        have r : (drawn τ).reads x = asOuts p := reads_rest τ p
        have l : TheMoverDrawn.reads (TheMoverDrawn.run τ u x.1) = asOuts (runs τ u p) := reads_run τ u (a_rest_is_settled τ p)
        have := hu x
        rw [r] at this
        exact l.symm.trans ((drawn_reads τ u x).symm.trans this)
      let p : Fin (g + 2) → Out := fun _ => (false, false)
      let p' : Fin (g + 2) → Out := Function.update p b (true, true)
      have same := alone u p p' a (by simp [p', ab])
      have ph : ∀ q, phases (asOuts (runs τ u q)) a = Complex.I ^ e a * phases (asOuts q) b := fun q => by
        rw [go, a_run_does_what_its_matrix_does, h, ← mulVec_mulVec, mulVec_diagonal, hs]
        congr 1; simp [P, mulVec, dotProduct]
      have x := ph p; have y := ph p'
      have eq : phases (asOuts (runs τ u p)) a = phases (asOuts (runs τ u p')) a := by simp [phases, asOuts, same]
      rw [x, y] at eq
      have := mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) eq
      simp [phases, asOuts, p, p', APFSib.MobiusOccupant.ContextHoldReach.ph] at this
      norm_num [Complex.ext_iff] at this
    · rw [h]; simp [Matrix.diagonal_mul, P, hs]
  obtain ⟨c, hc⟩ := op (Matrix.single 0 0 1) fun w hw => by
    ext a b
    by_cases ab : a = b
    · subst ab; rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single a (fun x _ hx => by rw [diag w hw a x (Ne.symm hx), zero_mul]) (by simp),
        Finset.sum_eq_single a (fun x _ hx => by rw [diag w hw x a hx, mul_zero]) (by simp), mul_comm]
    · rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single a (fun x _ hx => by rw [diag w hw a x (Ne.symm hx), zero_mul]) (by simp),
        Finset.sum_eq_single b (fun x _ hx => by rw [diag w hw x b hx, mul_zero]) (by simp)]
      have z : (Matrix.single 0 0 (1 : ℂ) : Matrix (Fin (g + 2)) (Fin (g + 2)) ℂ) a b = 0 := by
        rw [Matrix.single_apply, if_neg]; rintro ⟨rfl, rfl⟩; exact ab rfl
      rw [z]; simp
  have a := congrFun (congrFun hc 0) 0
  have b := congrFun (congrFun hc 1) 1
  simp at a b
  exact absurd (a.trans b.symm) one_ne_zero

/-- **Other steps do no harm.** Whatever else a context can do, copies and erasures among it, both conditions stand once its holds meet them. -/
theorem more_steps_do_no_harm {n : ℕ} {A B : Set (List (RMove n))} (h : A ⊆ B) : (OnePiece A → OnePiece B) ∧ (Reached A → Reached B) :=
  ⟨fun a M hM => a M fun w hw => hM w (h hw), fun a o => by obtain ⟨w, hw, e⟩ := a o; exact ⟨w, h hw, e⟩⟩

end APFSib.EveryContext
