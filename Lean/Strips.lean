/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Told

/-!
**Start from the strip.**

The question: if one starts from the strip, which can be recorded or not, what else is needed for the model?

Here the marks are put in twos from the start: `n` strips, each of two marks and one twist, and raw each of them runs. The question is what more has to be said before the model comes.
-/

set_option autoImplicit false

namespace Forcing

open Minimal.Stages (Reading Run Event State share)
open Simple (turn)

variable {n : ℕ} (C : System (Fin n × Bool))

/-- what a strip shows -/
def strip (o : Fin n × Bool → Bool) (a : Fin n) : Bool × Bool := (o (a, false), o (a, true))

/-- **Raw, a strip runs.** Any reading is met, and each strip can go one place on with the others left as they are -/
def Runs : Prop := (∀ o, ∃ x, C.reads x = o) ∧ ∀ a, ∃ w, ∀ x b, strip (C.reads (C.go w x)) b = if b = a then turn (strip (C.reads x) b) else strip (C.reads x) b

/-- **One way round.** If two states differ by every strip gone one place on, they still do after any step -/
def OneWay : Prop := ∀ s x y, (∀ a, strip (C.reads y) a = turn (strip (C.reads x) a)) → ∀ a, strip (C.reads (C.does s y)) a = turn (strip (C.reads (C.does s x)) a)

/-- **All alike.** Any strip can come to stand as any other stood -/
def AllAlike : Prop := ∀ a a', ∃ w, ∀ x, strip (C.reads (C.go w x)) a = strip (C.reads x) a'

variable {C}

theorem strip_ext {o o' : Fin n × Bool → Bool} (h : ∀ a, strip o a = strip o' a) : o = o' := by
  funext ⟨a, b⟩; have := h a; simp only [strip, Prod.mk.injEq] at this; cases b; exacts [this.1, this.2]

/-- all of them one place on -/
theorem all_run (h : Runs C) : ∃ w, ∀ x a, strip (C.reads (C.go w x)) a = turn (strip (C.reads x) a) := by
  choose w hw using h.2
  have key : ∀ L : List (Fin n), L.Nodup → ∀ x b, strip (C.reads (C.go (L.flatMap w) x)) b = if b ∈ L then turn (strip (C.reads x) b) else strip (C.reads x) b := fun L => by
    induction L with
    | nil => intro _ x b; simp [System.go]
    | cons a L ih =>
      intro nd x b
      obtain ⟨na, nd'⟩ := List.nodup_cons.1 nd
      rw [List.flatMap_cons, go_append, ih nd', hw]
      by_cases e : b = a
      · subst e; simp [na]
      · simp [e]
  exact ⟨(List.finRange n).flatMap w, fun x a => by rw [key _ (List.nodup_finRange n)]; simp⟩

/-- **From the strip.** Take `n` strips that run when raw. Say three things more: nothing is lost, there is one way round, and they are all alike. Then the four conditions hold, with the strips' own run as the common step -/
theorem from_the_strip (hn : 0 < n) (r : Runs C) (h1 : NothingLost C) (one : OneWay C) (alike : AllAlike C) : AllReached C ∧ OneMeasure C ∧ ∃ w, CommonStep C w := by
  have every := r.1
  obtain ⟨w, hw⟩ := all_run r
  have marks_ : ∀ x a, C.reads (C.go w x) (a, false) = !C.reads x (a, true) ∧ C.reads (C.go w x) (a, true) = C.reads x (a, false) := fun x a => by
    have := hw x a; simpa [strip, turn, Prod.ext_iff] using this
  have g : GoesWithAll C w := fun s x => strip_ext fun a => by
    rw [hw]; exact (one s x (C.go w x) (hw x) a).symm
  have reach : AllReached C := by
    obtain ⟨x0, -⟩ := every fun _ => true
    refine ⟨⟨x0⟩, fun x o => ?_⟩
    choose v hv using r.2
    have goes : ∀ p q : Bool × Bool, ∃ m : ℕ, m < 4 ∧ turn^[m] p = q := by decide
    -- set right one strip after another
    have times : ∀ a m x b, strip (C.reads (C.go (List.replicate m (v a)).flatten x)) b = if b = a then turn^[m] (strip (C.reads x) b) else strip (C.reads x) b := fun a m => by
      induction m with
      | zero => intro x b; simp [System.go]
      | succ m ih =>
        intro x b; rw [List.replicate_succ, List.flatten_cons, go_append, ih, hv]
        by_cases e : b = a <;> simp [e]
    have key : ∀ L : List (Fin n), L.Nodup → ∀ x, ∃ u, ∀ b, strip (C.reads (C.go u x)) b = if b ∈ L then strip o b else strip (C.reads x) b := fun L => by
      induction L with
      | nil => intro _ x; exact ⟨[], fun b => by simp [System.go]⟩
      | cons a L ih =>
        intro nd x
        obtain ⟨na, nd'⟩ := List.nodup_cons.1 nd
        obtain ⟨m, -, hm⟩ := goes (strip (C.reads x) a) (strip o a)
        obtain ⟨u, hu⟩ := ih nd' (C.go (List.replicate m (v a)).flatten x)
        refine ⟨(List.replicate m (v a)).flatten ++ u, fun b => ?_⟩
        rw [go_append, hu, times]
        by_cases e : b = a
        · subst e; simp [na, hm]
        · simp [e]
    obtain ⟨u, hu⟩ := key _ (List.nodup_finRange n) x
    exact ⟨u, strip_ext fun b => by rw [hu]; simp⟩
  have meas : OneMeasure C := by
    intro A symm inv
    -- a strip gone two places on, by itself: nothing between two strips
    have apart : ∀ a b a' b', a ≠ a' → A (a, b) (a', b') = 0 := fun a b a' b' ne => by
      obtain ⟨v, hv⟩ := r.2 a
      have two : ∀ x i, C.reads (C.go (v ++ v) x) i = xor (C.reads x i) (decide (i.1 = a)) := fun x ⟨c, d⟩ => by
        have := hv (C.go v x) c; rw [hv x c] at this
        rw [go_append]
        by_cases e : c = a
        · simp only [e, if_true, strip, turn, Prod.mk.injEq] at this ⊢; cases d <;> simp [this.1, this.2]
        · simp only [e, if_false, strip, Prod.mk.injEq] at this ⊢; cases d <;> simp [this.1, this.2, e]
      have := entries every inv (Equiv.refl _) (fun i => decide (i.1 = a)) two (a, b) (a', b')
      simp [sg, Ne.symm ne] at this; linarith
    let ν : Equiv.Perm Bool := ⟨Bool.not, Bool.not, by decide, by decide⟩
    have T := entries (w := w) every inv (Equiv.prodCongr (Equiv.refl (Fin n)) ν) (fun i => !i.2) (fun x i => by
      obtain ⟨a, b⟩ := i; cases b
      · simp [(marks_ x a).1, ν]
      · simp [(marks_ x a).2, ν])
    have dg : ∀ a, A (a, true) (a, true) = A (a, false) (a, false) := fun a => by have := T (a, false) (a, false); simpa [sg, ν] using this
    have off : ∀ a, A (a, false) (a, true) = 0 := fun a => by
      have := T (a, false) (a, true); have s := symm (a, false) (a, true)
      simp [sg, ν] at this; linarith
    have eq : ∀ a a', A (a, false) (a, false) = A (a', false) (a', false) := fun a a' => by
      obtain ⟨v, hv⟩ := alike a a'
      obtain ⟨ρ, t, h⟩ := steps_rearrange h1 every v
      have f : ∀ x, xor (C.reads x (ρ (a, false))) (t (a, false)) = C.reads x (a', false) := fun x => by
        rw [← h]; have := hv x; simp only [strip, Prod.mk.injEq] at this; exact this.1
      have e : ρ (a, false) = (a', false) := by
        by_contra ne
        obtain ⟨x, hx⟩ := every fun _ => false; obtain ⟨y, hy⟩ := every fun i => decide (i = ρ (a, false))
        have p := f x; have q := f y
        rw [hx] at p; rw [hy] at q; simp [Ne.symm ne] at p q; rw [p] at q; simp at q
      have k := entries every inv ρ t h (a, false) (a, false)
      rw [e] at k; rw [k]; cases t (a, false) <;> simp [sg]
    refine ⟨A (⟨0, hn⟩, false) (⟨0, hn⟩, false), ?_⟩
    rintro ⟨a, b⟩ ⟨a', b'⟩
    by_cases e : a = a'
    · subst e
      cases b <;> cases b'
      · simpa using eq a _
      · simpa using off a
      · simpa using (symm _ _).trans (off a)
      · simpa using (dg a).trans (eq a _)
    · rw [apart _ _ _ _ e, if_neg (by simp [e])]
  refine ⟨reach, meas, w, g, fun no => ?_, fun over => ?_⟩
  · obtain ⟨x, hx⟩ := every fun _ => true
    have a := (marks_ x ⟨0, hn⟩).1; rw [no, hx] at a; simp at a
  · obtain ⟨x, hx⟩ := every fun _ => true
    have b := (marks_ x ⟨0, hn⟩).2; rw [over, hx] at b; simp at b

/-- **the model is such strips,** at any number -/
theorem the_model_is_strips [Minimal.Stages.Movers] (n : ℕ) : Runs (model n) ∧ NothingLost (model n) ∧ OneWay (model n) ∧ AllAlike (model n) := by
  have st : ∀ (x : Reading n) a, strip (marks x) a = x a := fun x a => by simp [strip, marks]
  refine ⟨⟨marks_all, fun r => ⟨([.inl r] : Run n), ?_⟩⟩, model_nothing_lost n, ?_, fun a a' => ?_⟩
  · have : ∀ (x : Reading n) b, strip (marks (Simple.step (Minimal.Stages.Movers.mv n) (.inl r) x)) b = if b = r then turn (strip (marks x) b) else strip (marks x) b := fun x b => by
      rw [st, st]; rfl
    exact this
  · have : ∀ s (x y : Reading n), (∀ a, strip (marks y) a = turn (strip (marks x) a)) →
        ∀ a, strip (marks (Simple.step (Minimal.Stages.Movers.mv n) s y)) a = turn (strip (marks (Simple.step (Minimal.Stages.Movers.mv n) s x)) a) := fun s x y h a => by
      simp only [st] at h ⊢
      rcases s with r | j
      · by_cases e : a = r <;> simp [Simple.step, e, h]
      · simp [Simple.step, h]
    exact this
  · obtain ⟨u, hu⟩ := any_arrangement (Equiv.swap a a') fun _ => 0
    have : ∀ x : Reading n, strip (marks (Minimal.Stages.run u x)) a = strip (marks x) a' := fun x => by rw [st, st, hu]; simp
    exact ⟨u, this⟩

/-! ### And each of the three is needed -/

/-- **without one way round:** two strips that run, an exchange, and a mirror held to one of them. With the mirror nothing is left but real numbers -/
@[reducible] def mirrored : System (Fin 2 × Bool) where
  X := Reading 2
  reads := marks
  Step := Fin 4
  does := fun s x => match s with
    | 0 => fun a => if a = 0 then turn (x a) else x a
    | 1 => fun a => if a = 1 then turn (x a) else x a
    | 2 => fun a => x (a + 1)
    | 3 => fun a => if a = 0 then ((x a).2, (x a).1) else x a

/-- **Beside the strip, each of the three is needed.** For each there are two strips that run when raw and meet the other two, and not that one -/
theorem beside_the_strip :
    (Runs looksFirst ∧ ¬ NothingLost looksFirst ∧ OneWay looksFirst ∧ AllAlike looksFirst) ∧
    (Runs mirrored ∧ NothingLost mirrored ∧ ¬ OneWay mirrored ∧ AllAlike mirrored) ∧
    (Runs sideBySide ∧ NothingLost sideBySide ∧ OneWay sideBySide ∧ ¬ AllAlike sideBySide) := by
  refine ⟨⟨⟨marks_all, ?_⟩, looks_first.1, ?_, ?_⟩, ⟨⟨marks_all, ?_⟩, ?_, ?_, ?_⟩, ⟨⟨marks_all, ?_⟩, side_by_side.1, ?_, ?_⟩⟩
  · have : ∀ (a : Fin 2) (x : Reading 2) (b : Fin 2), strip (marks (looksFirst.go (if a = 0 then ([0] : List (Fin 4)) else [1]) x)) b = if b = a then turn (strip (marks x) b) else strip (marks x) b := by decide
    exact fun a => ⟨_, this a⟩
  · show ∀ (s : Fin 4) (x y : Reading 2), (∀ a, strip (marks y) a = turn (strip (marks x) a)) → ∀ a, strip (marks (looksFirst.does s y)) a = turn (strip (marks (looksFirst.does s x)) a)
    decide
  · have : ∀ (a a' : Fin 2) (x : Reading 2), strip (marks (looksFirst.go (if a = a' then ([] : List (Fin 4)) else [2]) x)) a = strip (marks x) a' := by decide
    exact fun a a' => ⟨_, this a a'⟩
  · have : ∀ (a : Fin 2) (x : Reading 2) (b : Fin 2), strip (marks (mirrored.go (if a = 0 then ([0] : List (Fin 4)) else [1]) x)) b = if b = a then turn (strip (marks x) b) else strip (marks x) b := by decide
    exact fun a => ⟨_, this a⟩
  · show ∀ (s : Fin 4) (x y : Reading 2), same (marks (mirrored.does s x)) (marks (mirrored.does s y)) = same (marks x) (marks y)
    decide
  · intro h
    have := h (3 : Fin 4) (fun _ => (true, true) : Reading 2) (fun _ => (false, true) : Reading 2) (by decide) 0
    exact absurd this (by decide)
  · have : ∀ (a a' : Fin 2) (x : Reading 2), strip (marks (mirrored.go (if a = a' then ([] : List (Fin 4)) else [2]) x)) a = strip (marks x) a' := by decide
    exact fun a a' => ⟨_, this a a'⟩
  · have : ∀ (a : Fin 2) (x : Reading 2) (b : Fin 2), strip (marks (sideBySide.go ([a] : List (Fin 2)) x)) b = if b = a then turn (strip (marks x) b) else strip (marks x) b := by decide
    exact fun a => ⟨_, this a⟩
  · show ∀ (s : Fin 2) (x y : Reading 2), (∀ a, strip (marks y) a = turn (strip (marks x) a)) → ∀ a, strip (marks (sideBySide.does s y)) a = turn (strip (marks (sideBySide.does s x)) a)
    decide
  · intro h
    obtain ⟨w, hw⟩ := h 0 1
    -- the first strip never hears of the second
    have one : ∀ (s : Fin 2) (x y : Reading 2), strip (marks x) 0 = strip (marks y) 0 → strip (marks (sideBySide.does s x)) 0 = strip (marks (sideBySide.does s y)) 0 := by decide
    have all : ∀ (w : List (Fin 2)) (x y : Reading 2), strip (marks x) 0 = strip (marks y) 0 → strip (marks (sideBySide.go w x)) 0 = strip (marks (sideBySide.go w y)) 0 := fun w => by
      induction w with
      | nil => intro x y h; exact h
      | cons s w ih => intro x y h; exact ih _ _ (one s x y h)
    have a := all w (fun _ => (true, true) : Reading 2) (fun a => if a = 0 then (true, true) else (false, false) : Reading 2) (by decide)
    have b := hw (fun _ => (true, true) : Reading 2); have c := hw (fun a => if a = 0 then (true, true) else (false, false) : Reading 2)
    change strip (marks (sideBySide.go w _)) 0 = _ at b; change strip (marks (sideBySide.go w _)) 0 = _ at c
    rw [b, c] at a; exact absurd a (by decide)

end Forcing
#print axioms Forcing.from_the_strip
#print axioms Forcing.beside_the_strip
#print axioms Forcing.the_model_is_strips
