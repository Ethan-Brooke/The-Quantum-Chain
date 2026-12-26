/-
name: APFBuilder_On_the_page_with_its_records_a_rings_second_line_crossed_alone_is_let_by_and_never_rests_where_no_record_would_be_moved_and_is_held_back_where_one_would
title: On the page with its records a rings second line crossed alone is let by and never rests where no record would be moved and is held back where one would
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 25 December 2026, for the seven cases that fail in the book The Quantum Chain, stated as the pull-back seat asked (25 December, 18:07). Carried on the author's word of 25 December, 18:25 ("Yes"), given for when the Auditor had passed it. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Chapter 6 of the book, on the page of row 5676. The rule by which that page crosses a line never does this: the four stages of crossLine cross the second line only while the first is crossed. What is said here is of the marks, with these lines given.
 Proved here: a_record_stays_as_it_is, no_record_changes, the_gates, the_first_gates, shut_out, after_two, let_by_it_goes_as_on_the_form, on_the_page_too_the_second_line_alone_never_rests, held_back_nothing_moves.
note: Passed by Auditor 348 (25 December 2026) as research, by comparison with draft 0.41 of the book, before this landing. Her limits: the page's own way of crossing a line never offers the second line alone. With these lines given, a free line reaches the course of the bare form two redrawings later, and a held line leaves the form at rest. Quiet speaks of four marks at the place of each record, and not of every mark of the page. Research under record 196: a case that fails, for the book. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_ThePageRedrawnWithTheSecondLineOfOneRingAloneCrossed
import Theorems.Thm_APFBuilder_With_the_second_line_of_a_ring_crossed_alone_the_form_never_rests_and_crossed_back_it_settles_some_knocks_on_or_never_rests_as_the_number_of_redrawings_falls
import Definitions.Def_APFBuilder_TheSecondLineOfARingCrossedAloneAndTheCourseOfThatRing

set_option autoImplicit false

namespace APFBuilder.TheBookDrawn

open APFSib.TheMoverDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

variable {n : ℕ}

theorem a_record_stays_as_it_is (b κ : Bool) (v w : Seen) (x : Cell) (h : Quiet κ x) : Quiet κ (cellStep b false v w x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [cellStep, cross, h1]
  · simp [cellStep, cross, h2, h4]
  · simp [cellStep, cross, h3]

theorem no_record_changes (r₀ : Fin (n + 1)) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) (k : ℕ) (o : Rd n) : Quiet (decide (o ∈ B)) (((lone r₀)^[k] (pageRest p B)).places o) := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih => rw [Function.iterate_succ_apply']; exact a_record_stays_as_it_is _ _ _ _ _ ih

/-- what the marks beside the lines come to: from the second redrawing on, the line is let by just where no record holds it -/
theorem the_gates (r₀ : Fin (n + 1)) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) (k : ℕ) :
    ((lone r₀)^[k + 2] (pageRest p B)).gates = gatesAt (only (.inl r₀)) B := by
  have hold : ∀ k ℓ, decide (∃ o, Touches ℓ o ∧ (((lone r₀)^[k] (pageRest p B)).places o).k = true) = held B ℓ := fun k ℓ => by
    unfold held; congr 1; refine propext (exists_congr fun o => and_congr_right fun _ => ?_)
    rw [(no_record_changes r₀ p B k o).2.2.2, decide_eq_true_eq]
  have e : ∀ k ℓ, (((lone r₀)^[k + 1] (pageRest p B)).gates ℓ).e = !only (.inl r₀) ℓ := fun k ℓ => by
    rw [Function.iterate_succ_apply']; simp [lone, redrawPage, cross]
  funext ℓ
  rw [show k + 2 = (k + 1) + 1 from rfl, Function.iterate_succ_apply']
  show Gate.mk (cross [only (.inl r₀) ℓ]) (cross [(((lone r₀)^[k + 1] (pageRest p B)).gates ℓ).e, decide (∃ o, Touches ℓ o ∧ (((lone r₀)^[k + 1] (pageRest p B)).places o).k = true)]) = _
  rw [hold, e]
  simp [gatesAt, APFBuilder.TheBookDrawn.through, cross]

theorem the_first_gates (r₀ : Fin (n + 1)) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) (ℓ : Name (n + 1) 2) :
    (((lone r₀)^[0] (pageRest p B)).gates ℓ).f = false ∧ (((lone r₀)^[1] (pageRest p B)).gates ℓ).f = false :=
  ⟨rfl, by simp [lone, redrawPage, cross, pageRest]⟩

/-- while no gate is open the form stands as it was -/
theorem shut_out (p : Fin (n + 1) → Out) (z : Page n) (r₀ : Fin (n + 1)) (h : ∀ ℓ, (z.gates ℓ).f = false) (hz : z.form = rest (twoMovers n) p) : (lone r₀ z).form = rest (twoMovers n) p := by
  show redraw (twoMovers n) ⟨atRest, fun ℓ => (z.gates ℓ).f⟩ z.form = _
  rw [show (⟨atRest, fun ℓ => (z.gates ℓ).f⟩ : Lines (n + 1) 2) = quiet by simp only [h]; rfl, hz]
  exact a_rest_is_settled _ _

theorem after_two (r₀ : Fin (n + 1)) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : ((lone r₀)^[2] (pageRest p B)).form = rest (twoMovers n) p := by
  have a := shut_out p (pageRest p B) r₀ (fun ℓ => (the_first_gates r₀ p B ℓ).1) rfl
  exact shut_out p ((lone r₀)^[1] (pageRest p B)) r₀ (fun ℓ => (the_first_gates r₀ p B ℓ).2) a

/-- **where no record would be moved,** the ring's second line crossed alone goes through, and the form does what it does on the tree, two redrawings later -/
theorem let_by_it_goes_as_on_the_form (r₀ : Fin (n + 1)) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) (hB : held B (.inl r₀) = false) (k : ℕ) :
    ((lone r₀)^[k + 2] (pageRest p B)).form = (redraw (twoMovers n) (passAlone (.inl r₀)))^[k] (rest (twoMovers n) p) := by
  induction k with
  | zero => exact after_two r₀ p B
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 from rfl, Function.iterate_succ_apply' (lone r₀) (k + 2), Function.iterate_succ_apply' (redraw (twoMovers n) (passAlone (.inl r₀))) k, ← ih]
    show redraw (twoMovers n) ⟨atRest, fun ℓ => (((lone r₀)^[k + 2] (pageRest p B)).gates ℓ).f⟩ _ = _
    rw [the_gates]
    congr 2
    funext ℓ
    by_cases q : ℓ = .inl r₀
    · subst q; simp [gatesAt, APFBuilder.TheBookDrawn.through, only, hB]
    · simp [gatesAt, APFBuilder.TheBookDrawn.through, only, q]

/-- so the page never rests -/
theorem on_the_page_too_the_second_line_alone_never_rests (r₀ : Fin (n + 1)) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) (hB : held B (.inl r₀) = false) (k : ℕ) :
    lone r₀ ((lone r₀)^[k + 2] (pageRest p B)) ≠ (lone r₀)^[k + 2] (pageRest p B) := fun e => by
  rw [← Function.iterate_succ_apply' (lone r₀)] at e
  have a := congrArg Page.form e
  rw [show (k + 2).succ = (k + 1) + 2 from rfl, let_by_it_goes_as_on_the_form r₀ p B hB, let_by_it_goes_as_on_the_form r₀ p B hB, Function.iterate_succ_apply'] at a
  exact the_second_line_alone_never_rests (twoMovers n) r₀ p k a

/-- **where a record stands that it would move,** nothing comes through, and the form stays at rest -/
theorem held_back_nothing_moves (r₀ : Fin (n + 1)) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) (hB : held B (.inl r₀) = true) (k : ℕ) :
    ((lone r₀)^[k] (pageRest p B)).form = rest (twoMovers n) p := by
  match k with
  | 0 => rfl
  | 1 => exact shut_out p (pageRest p B) r₀ (fun ℓ => (the_first_gates r₀ p B ℓ).1) rfl
  | k + 2 =>
    induction k with
    | zero => exact after_two r₀ p B
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 from rfl, Function.iterate_succ_apply' (lone r₀) (k + 2)]
      refine shut_out p _ r₀ (fun ℓ => ?_) ih
      rw [the_gates]
      by_cases q : ℓ = .inl r₀
      · subst q; simp [gatesAt, APFBuilder.TheBookDrawn.through, hB]
      · simp [gatesAt, APFBuilder.TheBookDrawn.through, only, q]

end APFBuilder.TheBookDrawn
