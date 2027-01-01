/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Strips
import MinimalChain

/-!
**The strip leads to the model, and the two ends of the book.**

The question: what bounds the model on either side?

The first theorem joins `Strips` to `Common`. The rest is of the page: `n` rings read against one, and a book. One end is the blank book, where nothing is recorded. The other is the full book, where everything is.
-/

set_option autoImplicit false

namespace Forcing

open Minimal.Stages (Reading Run Event State share)

/-- **The strip makes the model.** `n` strips that run when raw, with nothing lost, one way round, and all alike. Then the strips' marks are the outputs of rings, every step turns rings and exchanges rings, and every event of the model has one made of the system's own steps, with the same share in every state -/
theorem the_strip_makes_the_model [Minimal.Stages.Movers] {n : ℕ} {C : System (Fin n × Bool)} (hn : 0 < n) (r : Runs C) (h1 : NothingLost C) (one : OneWay C) (alike : AllAlike C) :
    ∃ (w : List C.Step) (m : ℕ) (e : Fin n × Bool ≃ Fin m × Bool), 0 < m ∧ (∀ x, shown e (C.reads (C.go w x)) = fun a => Simple.turn (shown e (C.reads x) a)) ∧
      (∀ s, ∃ u : Run m, ∀ x, shown e (C.reads (C.does s x)) = Minimal.Stages.run u (shown e (C.reads x))) ∧
      (∀ x y : Reading m, ∃ u, Own C e u ∧ Minimal.Stages.run u x = y) ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∀ (N : ℕ) (E : Event m), ∃ E' : Event m, (∀ S' ∈ E', ∀ u ∈ S', Own C e u) ∧ ∀ F : State m, share (k ^ 2 * N) E' F = share N E F := by
  obtain ⟨h2, h3, w, h4⟩ := from_the_strip hn r h1 one alike
  exact ⟨w, the_model_is_forced h1 h2 h3 h4 ⟨(⟨0, hn⟩, true)⟩⟩

end Forcing

namespace Minimal

open Simple (Bits turn step)

variable {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1)))

/-- **The blank end.** With nothing recorded, no line is stopped, and every reading is still open -/
theorem the_blank_end (P : Page n) (b : P.book = ∅) : (∀ ℓ : Line n m, ¬ Stopped σ P.book ℓ) ∧ (leftOpen P.book).card = 4 ^ n := by
  refine ⟨fun ℓ h => ?_, ?_⟩
  · cases ℓ with
    | hold s => obtain ⟨o, ho, -⟩ := h; rw [b] at ho; exact absurd ho (Finset.notMem_empty o)
    | record o => exact h
  · have := how_many_are_left P.book; rw [b] at this ⊢; simpa using this

/-- **The full end.** With everything recorded, and truly: every ring stands at one and the same place, so to exchange any of them changes nothing that is read; one reading is left open; and no line changes the page. Nothing more can happen on it -/
theorem the_full_end (hn : 0 < n) (P : Page n) (t : P.True) (f : P.book = Finset.univ) :
    (∀ a, P.reads a = (true, true)) ∧ (∀ ρ : Equiv.Perm (Fin n), (fun a => P.reads (ρ a)) = P.reads) ∧ (leftOpen P.book).card = 1 ∧ ∀ w : List (Line n m), run σ w P = P := by
  have at_ : ∀ a, P.reads a = (true, true) := fun a =>
    Prod.ext (t (a, false) (f ▸ Finset.mem_univ _)) (t (a, true) (f ▸ Finset.mem_univ _))
  have one : ∀ ℓ : Line n m, cross σ ℓ P = P := fun ℓ => by
    unfold cross; split_ifs with s
    · rcases ℓ with (i | j) | o
      · refine Page.ext (funext fun a => ?_) rfl
        refine Fin.cases (held_zero _ P) (fun b => ?_) a
        rw [held_succ]; split_ifs
        · rw [show recs P.book b = (true, true) by simp [recs, f]]; rfl
        · rfl
      · rfl
      · rfl
    · cases ℓ with
      | hold s' =>
        have still : ∀ a, ¬ Moves σ s' a := fun a h => by
          refine Fin.cases (motive := fun a => Moves σ s' a → False) (fun h => ?_) (fun a h => ?_) a h
          · exact s ⟨(⟨0, hn⟩, false), f ▸ Finset.mem_univ _, .inl h⟩
          · exact s ⟨(a, false), f ▸ Finset.mem_univ _, .inr h⟩
        exact Page.ext (funext fun a => step_apply σ s' _ a (still a)) rfl
      | record o =>
        dsimp only; split_ifs
        · exact Page.ext rfl (by show insert o P.book = P.book; exact Finset.insert_eq_self.2 (f ▸ Finset.mem_univ _))
        · rfl
  refine ⟨at_, fun ρ => funext fun a => (at_ _).trans (at_ _).symm, ?_, fun w => ?_⟩
  · have := how_many_are_left P.book
    rw [f, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm n 2, pow_mul] at this
    rw [f]; exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 2 ^ 2) n) (this.trans (by norm_num))
  · induction w with
    | nil => rfl
    | cons ℓ w ih => rw [run_cons, one, ih]

/-- **From the one end to the other.** From any page with a blank book some run fills the book -/
theorem from_blank_to_full (P : Page n) (b : P.book = ∅) : ∃ w : List (Line n m), (run σ w P).book = Finset.univ := by
  have turns : ∀ (a : Fin n) (k : ℕ) (Q : Page n), (∀ c, (a, c) ∉ Q.book) →
      (run σ (List.replicate k (.hold (.inl a.succ))) Q).book = Q.book ∧ (run σ (List.replicate k (.hold (.inl a.succ))) Q).reads a = turn^[k] (Q.reads a) := fun a k => by
    induction k with
    | zero => intro Q _; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro Q h
      have ns : ¬ Stopped σ Q.book (.hold (.inl a.succ)) := by
        rintro ⟨o, ho, h' | h'⟩
        · exact absurd (show (0 : Fin (n + 1)) = a.succ from h') (Fin.succ_ne_zero a).symm
        · have e : o.1 = a := Fin.succ_injective _ (show o.1.succ = a.succ from h')
          exact h o.2 (by rw [← e]; exact ho)
      have c : cross σ (.hold (.inl a.succ)) Q = { Q with ring := step σ (.inl a.succ) Q.ring } := if_neg ns
      have rd : (cross σ (.hold (.inl a.succ)) Q).reads a = turn (Q.reads a) := by
        rw [c]; show told (step σ (.inl a.succ) Q.ring 0) (step σ (.inl a.succ) Q.ring a.succ) = _
        rw [step_apply σ (.inl a.succ) _ 0 fun q => absurd (show (0 : Fin (n + 1)) = a.succ from q) (Fin.succ_ne_zero a).symm]
        rw [show step σ (.inl a.succ) Q.ring a.succ = turn (Q.ring a.succ) from by simp [step]]
        exact told_turn _ _
      rw [List.replicate_succ, run_cons]
      obtain ⟨i, j⟩ := ih (cross σ (.hold (.inl a.succ)) Q) (by rw [c]; exact h)
      exact ⟨i.trans (by rw [c]), j.trans (by rw [rd]; rfl)⟩
  have some_ : ∀ p : Place, ∃ k : ℕ, turn^[k] p = (true, true) := by
    have : ∀ p : Place, ∃ k : Fin 4, turn^[(k : ℕ)] p = (true, true) := by decide
    exact fun p => (this p).imp' Fin.val fun _ h => h
  have key : ∀ L : List (Fin n), L.Nodup → ∀ Q : Page n, (∀ a ∈ L, ∀ c, (a, c) ∉ Q.book) →
      ∃ w : List (Line n m), ∀ o, o ∈ (run σ w Q).book ↔ o ∈ Q.book ∨ o.1 ∈ L := fun L => by
    induction L with
    | nil => intro _ Q _; exact ⟨[], fun o => by simp⟩
    | cons a L ih =>
      intro nd Q h
      obtain ⟨na, nd'⟩ := List.nodup_cons.1 nd
      obtain ⟨k, hk⟩ := some_ (Q.reads a)
      obtain ⟨i, j⟩ := turns a k Q (h a (List.mem_cons_self))
      set R := run σ (List.replicate k (.hold (.inl a.succ))) Q with hR
      have rec_ : ∀ (S : Page n) (c : Bool), S.reads a = (true, true) → (cross σ (.record (a, c)) S).book = insert (a, c) S.book ∧ (cross σ (.record (a, c)) S).reads = S.reads := fun S c hS => by
        have d : S.shows (a, c) = true := by show side c (S.reads a) = true; rw [hS]; cases c <;> rfl
        have : cross σ (.record (a, c)) S = { S with book := insert (a, c) S.book } := by
          unfold cross; rw [if_neg (show ¬ Stopped σ S.book (.record (a, c)) from fun h => h)]; exact if_pos d
        rw [this]; exact ⟨rfl, rfl⟩
      obtain ⟨p1, p2⟩ := rec_ R false (j.trans hk)
      obtain ⟨q1, q2⟩ := rec_ (cross σ (.record (a, false)) R) true (by rw [p2]; exact j.trans hk)
      have bk : ∀ o, o ∈ (cross σ (.record (a, true)) (cross σ (.record (a, false)) R)).book ↔ o ∈ Q.book ∨ o.1 = a := fun o => by
        obtain ⟨c, d⟩ := o
        rw [q1, p1, i]; simp only [Finset.mem_insert, Prod.mk.injEq]
        cases d <;> simp <;> tauto
      obtain ⟨w, hw⟩ := ih nd' (cross σ (.record (a, true)) (cross σ (.record (a, false)) R)) (fun a' ha' c hc => by
        rcases (bk _).1 hc with h' | h'
        · exact h a' (List.mem_cons_of_mem _ ha') c h'
        · exact na ((show a' = a from h') ▸ ha'))
      refine ⟨List.replicate k (.hold (.inl a.succ)) ++ (.record (a, false) :: .record (a, true) :: w), fun o => ?_⟩
      rw [run_append, run_cons, run_cons, ← hR, hw, bk, List.mem_cons]; tauto
  obtain ⟨w, hw⟩ := key _ (List.nodup_finRange n) P (by rw [b]; simp)
  exact ⟨w, by ext o; rw [hw]; simp⟩

/-- the own lines of the rings lead from any page to every reading that its records allow, and to no other, and record nothing -/
theorem what_is_open_can_be_reached (P : Page n) (y : Bits n) : (∀ o ∈ P.book, side o.2 (y o.1) = P.shows o) ↔ ∃ l : List (Fin n), (run σ (l.map fun a => .hold (.inl a.succ)) P).reads = y ∧ (run σ (l.map fun a => .hold (.inl a.succ)) P).book = P.book := by
  constructor
  · intro h
    have one : ∀ (a : Fin n) (k : ℕ) (Q : Page n), (run σ ((List.replicate k a).map fun a => .hold (.inl a.succ)) Q).book = Q.book ∧
        (run σ ((List.replicate k a).map fun a => .hold (.inl a.succ)) Q).reads = Function.update Q.reads a ((ownStep (recs Q.book a))^[k] (Q.reads a)) := fun a k => by
      induction k with
      | zero => intro Q; exact ⟨rfl, by simp⟩
      | succ k ih =>
        intro Q; rw [List.replicate_succ, List.map_cons, run_cons]
        obtain ⟨i, j⟩ := ih (cross σ (.hold (.inl a.succ)) Q); obtain ⟨b, c⟩ := own_line σ a Q
        exact ⟨i.trans b, by rw [j, c, b, Function.update_self, Function.update_idem, Function.iterate_succ_apply]⟩
    have can : ∀ (c : Bool × Bool) (x z : Place), (c.1 = true → side false z = side false x) → (c.2 = true → side true z = side true x) → ∃ k : Fin 4, (ownStep c)^[k.val] x = z := by decide
    have key : ∀ L : List (Fin n), L.Nodup → ∀ Q : Page n, (∀ o ∈ Q.book, side o.2 (y o.1) = Q.shows o) → ∃ l : List (Fin n), (run σ (l.map fun a => .hold (.inl a.succ)) Q).book = Q.book ∧ (run σ (l.map fun a => .hold (.inl a.succ)) Q).reads = fun a => if a ∈ L then y a else Q.reads a := fun L => by
      induction L with
      | nil => intro _ Q _; exact ⟨[], rfl, by simp⟩
      | cons a L ih =>
        intro nd Q hQ
        obtain ⟨na, nd'⟩ := List.nodup_cons.1 nd
        obtain ⟨k, hk⟩ := can (recs Q.book a) (Q.reads a) (y a) (fun c => hQ (a, false) (of_decide_eq_true c)) (fun c => hQ (a, true) (of_decide_eq_true c))
        obtain ⟨b, c⟩ := one a k Q; rw [hk] at c
        obtain ⟨l, d, e⟩ := ih nd' (run σ ((List.replicate k.val a).map fun a => .hold (.inl a.succ)) Q) (fun o ho => by
          rw [b] at ho; show _ = side o.2 (Page.reads _ o.1); rw [c]
          by_cases q : o.1 = a
          · rw [q, Function.update_self]
          · rw [Function.update_of_ne q]; exact hQ o ho)
        refine ⟨List.replicate k.val a ++ l, by rw [List.map_append, run_append, d, b], ?_⟩
        rw [List.map_append, run_append, e, c]; funext r
        by_cases q : r = a
        · subst q; simp [na]
        · simp [q]
    obtain ⟨l, b, e⟩ := key _ (List.nodup_finRange n) P h
    exact ⟨l, by rw [e]; simp, b⟩
  · rintro ⟨l, rfl, -⟩ o ho; exact what_is_recorded_stays σ _ P o ho

/-- **Every road gets there.** From any page whose records are true some run fills the book -/
theorem from_anywhere_to_full (P : Page n) (t : P.True) : ∃ w : List (Line n m), (run σ w P).book = Finset.univ := by
  obtain ⟨l, e, b⟩ := (what_is_open_can_be_reached σ P fun _ => (true, true)).1 fun o ho => by rw [t o ho]; obtain ⟨a, c⟩ := o; cases c <;> rfl
  have rec_ : ∀ (L : List (Output n)) (Q : Page n), (∀ o, Q.shows o = true) → (run σ (L.map .record) Q).book = L.toFinset ∪ Q.book := fun L => by
    induction L with
    | nil => intro Q _; simp
    | cons o L ih =>
      intro Q h
      have c : cross σ (.record o) Q = { Q with book := insert o Q.book } := by
        unfold cross; rw [if_neg (show ¬ Stopped σ Q.book (.record o) from fun h => h)]; exact if_pos (h o)
      rw [List.map_cons, run_cons, ih _ (by rw [c]; exact h), c]; ext q; simp
  refine ⟨(l.map fun a => .hold (.inl a.succ)) ++ (Finset.univ : Finset (Output n)).toList.map .record, ?_⟩
  rw [run_append, rec_ _ _ fun o => by show side o.2 (Page.reads _ o.1) = true; rw [e]; cases o.2 <;> rfl]
  simp

end Minimal
#print axioms Forcing.the_strip_makes_the_model
#print axioms Minimal.the_blank_end
#print axioms Minimal.the_full_end
#print axioms Minimal.from_blank_to_full
#print axioms Minimal.what_is_open_can_be_reached
#print axioms Minimal.from_anywhere_to_full
