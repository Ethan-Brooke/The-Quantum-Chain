/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 701; research, record 196)
name: APFOne_one_mark_at_a_time_is_the_run_kept_free_of_any_order_among_the_marks_two_one_mark_moves_always_agree_and_the_tick_is_one_of_them
title: One mark at a time (Sib 424's C) is the run kept free of any order among the marks: at each tick of a knock's
 run, any two marks that would move give the same state when either moves alone, and then the tick is that one move
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 19:02 Pacific: "Yes - let's get the other conditions into lean also,
 and audit the reading". Built on Sib's definitions of row 1527.
status: PROVED (standard axioms).
statement: in words. A mark would move at a state z, under input a, when its cross differs from its mark. A one-mark
 move takes z to z with that one mark set to its cross.
 1. At any state: any two marks that would move give the same state when either moves alone, exactly when at most
    one mark moves at the tick.
 2. When at most one mark would move, the tick is the one-mark move of any mark that would move; when none would, the
    tick leaves the state as it is.
 3. So a network meets C at its held states exactly when, at every tick of every knock's run, the one-mark moves of
    the marks that would move all agree: the run is the same whichever mark is taken to move first, and the tick is
    that move.
note: C is not derived here from anything on file. Statements 1 to 3 say what it is: the run between held states
 needs no order among the marks, the run in ticks and the run in one-mark moves are one run. What grounds it is put
 to the author. Research row: not an installed count change (record 196). No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_NetworksOfMarksWhatTheChainAsksOfARingAndTheCountsTwoKnocksOn

set_option autoImplicit false

open APFSib.EightMarks

namespace APFOne.TheRingsConditions

/-- 1. Two one-mark moves always agree exactly when at most one mark moves at the tick. -/
theorem two_one_mark_moves_always_agree_iff_at_most_one_mark_moves {n : ℕ} (w : Net n) (a : Bool)
    (z : Fin n → Bool) :
    (∀ i j : Fin n, step w a z i ≠ z i → step w a z j ≠ z j →
        Function.update z i (step w a z i) = Function.update z j (step w a z j)) ↔
      (Finset.univ.filter fun i => step w a z i ≠ z i).card ≤ 1 := by
  rw [Finset.card_le_one]
  constructor
  · intro hag i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij
    have e := congrFun (hag i j hi hj) i
    rw [Function.update_self, Function.update_of_ne hij] at e
    exact hi e
  · intro h1 i j hi hj
    have hij : i = j := h1 i (by simpa using hi) j (by simpa using hj)
    subst hij
    rfl

/-- 2. With at most one mark moving, the tick is the one-mark move of a mark that would move. -/
theorem with_one_mark_moving_the_tick_is_its_move {n : ℕ} (w : Net n) (a : Bool) (z : Fin n → Bool)
    (h1 : (Finset.univ.filter fun i => step w a z i ≠ z i).card ≤ 1) (i : Fin n) (hi : step w a z i ≠ z i) :
    step w a z = Function.update z i (step w a z i) := by
  rw [Finset.card_le_one] at h1
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self]
  · rw [Function.update_of_ne hk]
    by_contra hne
    exact hk (h1 k (by simpa using hne) i (by simpa using hi))

/-- 2. With no mark moving, the tick leaves the state as it is. -/
theorem with_no_mark_moving_the_tick_leaves_the_state {n : ℕ} (w : Net n) (a : Bool) (z : Fin n → Bool)
    (h0 : ∀ i, step w a z i = z i) : step w a z = z :=
  funext h0

/-- 3. C at the held states: at every tick of every knock's run, the one-mark moves of the marks that would move
all agree. -/
theorem one_at_a_time_iff_every_run_needs_no_order_among_the_marks {n : ℕ} (w : Net n)
    (h : Fin 4 → Fin n → Bool) :
    OneAtATime w h ↔ ∀ (c : Fin 4) (t : ℕ) (i j : Fin n),
      step w (inputAt (c + 1)) (run w (inputAt (c + 1)) (h c) t) i ≠ run w (inputAt (c + 1)) (h c) t i →
      step w (inputAt (c + 1)) (run w (inputAt (c + 1)) (h c) t) j ≠ run w (inputAt (c + 1)) (h c) t j →
      Function.update (run w (inputAt (c + 1)) (h c) t) i
          (step w (inputAt (c + 1)) (run w (inputAt (c + 1)) (h c) t) i) =
        Function.update (run w (inputAt (c + 1)) (h c) t) j
          (step w (inputAt (c + 1)) (run w (inputAt (c + 1)) (h c) t) j) := by
  have hrun : ∀ (c : Fin 4) (t : ℕ), run w (inputAt (c + 1)) (h c) (t + 1) =
      step w (inputAt (c + 1)) (run w (inputAt (c + 1)) (h c) t) := by
    intro c t
    simp only [run]
    rw [Function.iterate_succ_apply']
  constructor
  · intro hC c t
    have := hC c t
    rw [hrun] at this
    exact (two_one_mark_moves_always_agree_iff_at_most_one_mark_moves w _ _).2 this
  · intro hag c t
    rw [hrun]
    exact (two_one_mark_moves_always_agree_iff_at_most_one_mark_moves w _ _).1 (hag c t)

/-- 3. Under C, every tick of a knock's run is a one-mark move or no move. -/
theorem under_C_every_tick_is_one_mark_move_or_none {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool)
    (hC : OneAtATime w h) (c : Fin 4) (t : ℕ) :
    run w (inputAt (c + 1)) (h c) (t + 1) = run w (inputAt (c + 1)) (h c) t ∨
      ∃ i, run w (inputAt (c + 1)) (h c) (t + 1) =
        Function.update (run w (inputAt (c + 1)) (h c) t) i
          (step w (inputAt (c + 1)) (run w (inputAt (c + 1)) (h c) t) i) := by
  have hrun : run w (inputAt (c + 1)) (h c) (t + 1) =
      step w (inputAt (c + 1)) (run w (inputAt (c + 1)) (h c) t) := by
    simp only [run]
    rw [Function.iterate_succ_apply']
  have h1 := hC c t
  rw [hrun] at h1 ⊢
  by_cases hex : ∃ i, step w (inputAt (c + 1)) (run w (inputAt (c + 1)) (h c) t) i ≠
      run w (inputAt (c + 1)) (h c) t i
  · obtain ⟨i, hi⟩ := hex
    exact Or.inr ⟨i, with_one_mark_moving_the_tick_is_its_move w _ _ h1 i hi⟩
  · push Not at hex
    exact Or.inl (with_no_mark_moving_the_tick_leaves_the_state w _ _ hex)

end APFOne.TheRingsConditions
