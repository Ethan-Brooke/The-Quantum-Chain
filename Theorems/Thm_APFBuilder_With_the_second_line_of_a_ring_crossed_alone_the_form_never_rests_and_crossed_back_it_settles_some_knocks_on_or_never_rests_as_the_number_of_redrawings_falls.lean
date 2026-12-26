/-
name: APFBuilder_With_the_second_line_of_a_ring_crossed_alone_the_form_never_rests_and_crossed_back_it_settles_some_knocks_on_or_never_rests_as_the_number_of_redrawings_falls
title: With the second line of a ring crossed alone the form never rests and crossed back it settles some knocks on or never rests as the number of redrawings falls
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 25 December 2026, for the seven cases that fail in the book The Quantum Chain, stated as the pull-back seat asked (25 December, 18:07). Carried on the author's word of 25 December, 18:25 ("Yes"), given for when the Auditor had passed it. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Chapter 6 of the book, on the form of rings and movers of row 5625, for any number of rings and movers. After six redrawings it goes round every sixteen and not every eight. All marks are redrawn together at each redrawing.
 Proved here: goes_round, never_rests, alone_course, alone_back, too_soon, alone_round, passAlone_lines, quiet_lines, the_form_with_the_second_line_alone, the_second_line_alone_never_rests, it_goes_round_every_sixteen, crossed_back_at_a_bad_time_it_never_rests, crossed_back_at_any_other_time_it_is_so_many_knocks_on, crossed_alone_and_crossed_back_is_three_knocks, the_first_line_back_too_soon_never_settles, the_first_line_back_too_soon_does_not_settle.
note: Passed by Auditor 348 (25 December 2026) as research, by comparison with draft 0.41 of the book, before this landing. Her limits: all marks are redrawn together, from rest, with the lines given and no mover bringing anything. From the sixth redrawing the form repeats every sixteen. The course of the single marks is a program's and is not here. Research under record 196: a case that fails, for the book. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheSecondLineOfARingCrossedAloneAndTheCourseOfThatRing

set_option autoImplicit false

namespace APFSib.TheMoverDrawn

variable {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N))

/-- what comes back once goes round for ever -/
theorem goes_round {α : Type*} (f : α → α) (x : α) (a b : ℕ) (hb : 0 < b) (h : f^[a + b] x = f^[a] x) (t : ℕ) : ∃ s, s < a + b ∧ s % b = t % b ∧ f^[t] x = f^[s] x := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases c : t < a + b
    · exact ⟨t, c, rfl, rfl⟩
    · obtain ⟨s, h1, h2, h3⟩ := ih (t - b) (by omega)
      refine ⟨s, h1, h2.trans ?_, ?_⟩
      · conv_rhs => rw [show t = t - b + b by omega, Nat.add_mod_right]
      · rw [← h3, show t = (t - (a + b)) + (a + b) by omega, Function.iterate_add_apply, h, ← Function.iterate_add_apply]
        congr 1; omega

/-- a ring that goes round and never stays as it is, on the whole form -/
theorem never_rests (L : Lines N m) (r₀ : Fin N) (shut pass : Bool) (p : Fin N → Out) (z : Ring × Lift)
    (h1 : ∀ k, L.shut k = if k = .inl r₀ then shut else false) (h2 : ∀ k, L.pass k = if k = .inl r₀ then pass else false)
    (a b : ℕ) (hb : 0 < b) (h : (pair shut pass)^[a + b] z = (pair shut pass)^[a] z)
    (q : ∀ s < a + b, ((pair shut pass)^[s] z).2.brings = .none ∧ ((pair shut pass)^[s + 1] z).1 ≠ ((pair shut pass)^[s] z).1) (k : ℕ) :
    redraw τ L ((redraw τ L)^[k] (ownStage τ r₀ p z.1 z.2)) ≠ (redraw τ L)^[k] (ownStage τ r₀ p z.1 z.2) := by
  have br : ∀ t, ((pair shut pass)^[t] z).2.brings = .none := fun t => by
    obtain ⟨s, hs, _, e⟩ := goes_round _ z a b hb h t; rw [e]; exact (q s hs).1
  have ne : ∀ t, ((pair shut pass)^[t + 1] z).1 ≠ ((pair shut pass)^[t] z).1 := fun t => by
    obtain ⟨s, hs, _, e⟩ := goes_round _ z a b hb h t
    rw [Function.iterate_succ_apply', e, ← Function.iterate_succ_apply' (pair shut pass)]; exact (q s hs).2
  intro e
  rw [← Function.iterate_succ_apply' (redraw τ L)] at e
  have g := fun k => own_phase τ k L r₀ shut pass p z.1 z.2 h1 h2 fun t _ => br t
  have e' := (g (k + 1)).symm.trans (e.trans (g k))
  have := congrArg Prod.fst (congrFun e' r₀)
  simp only [if_true] at this
  exact ne k this

theorem alone_course : ∀ p : Out, alone p 22 = alone p 6 ∧ (alone p 14).1 ≠ (alone p 6).1 ∧ ∀ s < 22, (alone p s).2.brings = .none ∧ (alone p (s + 1)).1 ≠ (alone p s).1 := by decide +kernel

theorem alone_back : ∀ p : Out, ∀ h < 22, (∀ t < 12, ((pair false false)^[t] (alone p h)).2.brings = .none) ∧
    (h % 4 ≠ 1 → (pair false false)^[12] (alone p h) = (ringRest (on^[(h % 16 + 2) / 4] p), liftRest (on^[(h % 16 + 2) / 4] p))) ∧
    (h % 4 = 1 → (pair false false)^[12] (alone p h) = (pair false false)^[10] (alone p h) ∧ ∀ s < 12, ((pair false false)^[s + 1] (alone p h)).1 ≠ ((pair false false)^[s] (alone p h)).1) := by decide +kernel

theorem too_soon : ∀ p : Out, (pair false true)^[23] (ringPassed p, liftRest (on p)) = (pair false true)^[7] (ringPassed p, liftRest (on p)) ∧
    ∀ s < 23, ((pair false true)^[s] (ringPassed p, liftRest (on p))).2.brings = .none ∧
      ((pair false true)^[s + 1] (ringPassed p, liftRest (on p))).1 ≠ ((pair false true)^[s] (ringPassed p, liftRest (on p))).1 := by decide +kernel

theorem alone_round (p : Out) (t : ℕ) : ∃ s, s < 22 ∧ s % 16 = t % 16 ∧ alone p t = alone p s :=
  goes_round (pair false true) (ringRest p, liftRest p) 6 16 (by decide) (alone_course p).1 t

theorem passAlone_lines (r₀ : Fin N) : (∀ k, (passAlone (m := m) (.inl r₀)).shut k = if k = .inl r₀ then false else false) ∧
    ∀ k, (passAlone (m := m) (.inl r₀)).pass k = if k = .inl r₀ then true else false := ⟨fun k => by simp [passAlone], fun k => by simp [passAlone]⟩

theorem quiet_lines (r₀ : Fin N) : (∀ k, (quiet (N := N) (m := m)).shut k = if k = .inl r₀ then false else false) ∧
    ∀ k, (quiet (N := N) (m := m)).pass k = if k = .inl r₀ then false else false := ⟨fun k => by simp [quiet], fun k => by simp [quiet]⟩

/-- the whole form after so many redrawings with the second line of ring `r₀` crossed alone: that ring and what follows it move, and nothing else -/
theorem the_form_with_the_second_line_alone (r₀ : Fin N) (p : Fin N → Out) (h : ℕ) :
    (redraw τ (passAlone (.inl r₀)))^[h] (rest τ p) = ownStage τ r₀ p (alone (p r₀) h).1 (alone (p r₀) h).2 := by
  rw [(own_stages τ r₀ p).1]
  exact own_phase τ h _ r₀ false true p _ _ (passAlone_lines r₀).1 (passAlone_lines r₀).2 fun t _ => by
    obtain ⟨s, hs, _, e⟩ := alone_round (p r₀) t
    show (alone (p r₀) t).2.brings = _
    rw [e]; exact ((alone_course (p r₀)).2.2 s hs).1

/-- **1.** with the second line of a ring crossed alone, the page never rests -/
theorem the_second_line_alone_never_rests (r₀ : Fin N) (p : Fin N → Out) (k : ℕ) :
    redraw τ (passAlone (.inl r₀)) ((redraw τ (passAlone (.inl r₀)))^[k] (rest τ p)) ≠ (redraw τ (passAlone (.inl r₀)))^[k] (rest τ p) := by
  rw [(own_stages τ r₀ p).1]
  exact never_rests τ _ r₀ false true p (ringRest (p r₀), liftRest (p r₀)) (passAlone_lines r₀).1 (passAlone_lines r₀).2 6 16 (by decide) (alone_course (p r₀)).1 (alone_course (p r₀)).2.2 k

/-- after six redrawings the whole page goes round every sixteen, and not every eight -/
theorem it_goes_round_every_sixteen (r₀ : Fin N) (p : Fin N → Out) :
    (∀ k, 6 ≤ k → (redraw τ (passAlone (.inl r₀)))^[k + 16] (rest τ p) = (redraw τ (passAlone (.inl r₀)))^[k] (rest τ p)) ∧
      (redraw τ (passAlone (.inl r₀)))^[14] (rest τ p) ≠ (redraw τ (passAlone (.inl r₀)))^[6] (rest τ p) := by
  constructor
  · intro k hk
    have : alone (p r₀) (k + 16) = alone (p r₀) k := by
      have a := (alone_course (p r₀)).1
      show (pair false true)^[k + 16] _ = (pair false true)^[k] _
      rw [show k + 16 = (k - 6) + 22 by omega, Function.iterate_add_apply]
      conv_rhs => rw [show k = (k - 6) + 6 by omega, Function.iterate_add_apply]
      exact congrArg _ a
    rw [the_form_with_the_second_line_alone, the_form_with_the_second_line_alone, this]
  · intro e
    rw [the_form_with_the_second_line_alone, the_form_with_the_second_line_alone] at e
    have := congrArg Prod.fst (congrFun e r₀)
    simp only [ownStage, if_true] at this
    exact (alone_course (p r₀)).2.1 this

/-- **2.** crossed back after `h` redrawings. Where `h` leaves 1 over by fours, the page never rests again -/
theorem crossed_back_at_a_bad_time_it_never_rests (r₀ : Fin N) (p : Fin N → Out) (h : ℕ) (hh : h % 4 = 1) (k : ℕ) :
    redraw τ quiet ((redraw τ quiet)^[k] ((redraw τ (passAlone (.inl r₀)))^[h] (rest τ p))) ≠ (redraw τ quiet)^[k] ((redraw τ (passAlone (.inl r₀)))^[h] (rest τ p)) := by
  obtain ⟨s, hs, hm, e⟩ := alone_round (p r₀) h
  obtain ⟨b, _, c⟩ := alone_back (p r₀) s hs
  obtain ⟨c1, c2⟩ := c (by omega)
  rw [the_form_with_the_second_line_alone, e]
  exact never_rests τ _ r₀ false false p (alone (p r₀) s) (quiet_lines r₀).1 (quiet_lines r₀).2 10 2 (by decide) c1 (fun t ht => ⟨b t ht, c2 t ht⟩) k

/-- at every other time it settles, a number of knocks on: none for 0, one for 2 to 4, two for 6 to 8, three for 10 to 12, four for 14 to 16, which is where it was, and so round by sixteens -/
theorem crossed_back_at_any_other_time_it_is_so_many_knocks_on (r₀ : Fin N) (p : Fin N → Out) (h : ℕ) (hh : h % 4 ≠ 1) :
    settle τ quiet ((redraw τ (passAlone (.inl r₀)))^[h] (rest τ p)) = rest τ (Function.update p r₀ (on^[(h % 16 + 2) / 4] (p r₀))) := by
  obtain ⟨s, hs, hm, e⟩ := alone_round (p r₀) h
  obtain ⟨b, c, _⟩ := alone_back (p r₀) s hs
  have c' := c (by omega)
  rw [hm] at c'
  rw [the_form_with_the_second_line_alone, e, settle]
  refine (own_phase τ 12 _ r₀ false false p _ _ (quiet_lines r₀).1 (quiet_lines r₀).2 b).trans ?_
  show (fun r => (if r = r₀ then ((pair false false)^[12] (alone (p r₀) s)).1 else ringRest (p r), fun j => if τ j r = r₀ then ((pair false false)^[12] (alone (p r₀) s)).2 else liftRest (p (τ j r)))) = _
  rw [c']
  funext r
  refine Prod.ext ?_ (funext fun j => ?_)
  · by_cases q : r = r₀
    · subst q; simp [rest]
    · simp [rest, q, Function.update_of_ne]
  · by_cases q : τ j r = r₀
    · simp [rest, q]
    · simp [rest, q, Function.update_of_ne]

/-- **3.** so crossed for twelve redrawings, crossed back, and settled for twelve, the ring rests three knocks on, and not one -/
theorem crossed_alone_and_crossed_back_is_three_knocks (r₀ : Fin N) (p : Fin N → Out) :
    settle τ quiet (settle τ (passAlone (.inl r₀)) (rest τ p)) = rest τ (Function.update p r₀ (on (on (on (p r₀))))) :=
  crossed_back_at_any_other_time_it_is_so_many_knocks_on τ r₀ p 12 (by decide)

/-- **4.** and in the step itself, the first line crossed back while the second is still crossed: the page never rests -/
theorem the_first_line_back_too_soon_never_settles (r₀ : Fin N) (p : Fin N → Out) (k : ℕ) :
    let x := settle τ (passAt (.inl r₀)) (settle τ (shutAt (.inl r₀)) (rest τ p))
    redraw τ (passAlone (.inl r₀)) ((redraw τ (passAlone (.inl r₀)))^[k] x) ≠ (redraw τ (passAlone (.inl r₀)))^[k] x := by
  obtain ⟨a, b, c, _⟩ := own_stages τ r₀ p
  intro x
  have hx : x = ownStage τ r₀ p (ringPassed (p r₀)) (liftRest (on (p r₀))) := by show settle τ _ (settle τ _ (rest τ p)) = _; rw [a, b, c]
  rw [hx]
  exact never_rests τ _ r₀ false true p (ringPassed (p r₀), liftRest (on (p r₀))) (passAlone_lines r₀).1 (passAlone_lines r₀).2 7 16 (by decide) (too_soon (p r₀)).1 (too_soon (p r₀)).2 k

theorem the_first_line_back_too_soon_does_not_settle (r₀ : Fin N) (p : Fin N → Out) :
    let x := settle τ (passAt (.inl r₀)) (settle τ (shutAt (.inl r₀)) (rest τ p))
    redraw τ (passAlone (.inl r₀)) (settle τ (passAlone (.inl r₀)) x) ≠ settle τ (passAlone (.inl r₀)) x :=
  the_first_line_back_too_soon_never_settles τ r₀ p 12

end APFSib.TheMoverDrawn
