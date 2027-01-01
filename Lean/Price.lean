/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Ends

/-!
**The occupant is two strips that can be exchanged, and what a record can cost.**

An occupant is two strips that can be exchanged. The question: does it follow that every record has one price?

Here a set of records may cost any number at all to begin with. The question is what prices are left.
-/

set_option autoImplicit false

namespace Forcing

open Minimal.Stages (Reading Run Event State share)
open Simple (turn)

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **the records of a comparison:** hold one reading against another, and record every mark at which they are alike -/
def kept (o o' : S → Bool) : Finset S := Finset.univ.filter fun p => o p = o' p

/-- how many they are is how much alike the two are: the first sentence and the bill count one thing -/
theorem kept_card (o o' : S → Bool) : (kept o o').card = same o o' := rfl

variable (V : Finset S → ℝ)

/-- **What runs cost goes by their tally.** Two lots of runs that make the same records equally often cost the same -/
def ByTally : Prop := ∀ F G : List (Finset S), (∀ p, F.countP (fun K => p ∈ K) = G.countP (fun K => p ∈ K)) → (F.map V).sum = (G.map V).sum

/-- **Raw, no bill changes.** A step that makes no record leaves the bill of holding any two states together as it was -/
def NoBillChanges (C : System S) : Prop := ∀ s x y, V (kept (C.reads (C.does s x)) (C.reads (C.does s y))) = V (kept (C.reads x) (C.reads y))

variable {V}

/-- **By the tally, prices add,** and a run with no record costs nothing -/
theorem prices_add (t : ByTally V) (K : Finset S) : V K = ∑ p ∈ K, V {p} := by
  have := t [K] (K.toList.map fun p => {p}) fun p => by
    have e : ∀ L : List S, L.Nodup → (L.map fun q => ({q} : Finset S)).countP (fun K => p ∈ K) = if p ∈ L then 1 else 0 := fun L nd => by
      induction L with
      | nil => simp
      | cons q L ih =>
        obtain ⟨nq, nd'⟩ := List.nodup_cons.1 nd
        rw [List.map_cons, List.countP_cons, ih nd']
        by_cases c : p = q
        · subst c; simp [nq]
        · simp [c]
    rw [e _ K.nodup_toList]; by_cases h : p ∈ K <;> simp [h]
  simpa using this

theorem no_bill_changes_go {C : System S} (h : NoBillChanges V C) (w : List C.Step) (x y : C.X) : V (kept (C.reads (C.go w x)) (C.reads (C.go w y))) = V (kept (C.reads x) (C.reads y)) := by
  induction w generalizing x y with
  | nil => rfl
  | cons s w ih => exact (ih _ _).trans (h s x y)

variable {n : ℕ}

/-- raw, what is unlike between two states costs what it did -/
theorem unlike_keeps {C : System S} (t : ByTally V) (h : NoBillChanges V C) (w : List C.Step) (x y : C.X) :
    (∑ p, if C.reads (C.go w x) p = C.reads (C.go w y) p then 0 else V {p}) = ∑ p, if C.reads x p = C.reads y p then 0 else V {p} := by
  classical
  have add := prices_add t
  have less : ∀ o o' : S → Bool, V (kept o o') = V Finset.univ - ∑ p, if o p = o' p then 0 else V {p} := fun o o' => by
    rw [add, add Finset.univ, kept, Finset.sum_filter, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have := no_bill_changes_go h w x y; rw [less, less] at this; linarith

/-- **The two sides of a strip cost the same,** since the strip's own run brings the one to where the other was -/
theorem sides_cost_alike {C : System (Fin n × Bool)} (r : Runs C) {V : Finset (Fin n × Bool) → ℝ} (t : ByTally V) (h : NoBillChanges V C) (a : Fin n) : V {(a, false)} = V {(a, true)} := by
  classical
  have every := r.1
  have keep := unlike_keeps t h
  obtain ⟨z, hz⟩ := every fun _ => false
  obtain ⟨w, hw⟩ := r.2 a
  obtain ⟨y, hy⟩ := every fun p => decide (p = (a, true))
  have k := keep w z y
  have rz : ∀ b c, C.reads (C.go w z) (b, c) = if b = a then !c else false := fun b c => by
    have := hw z b; rw [hz] at this
    by_cases e : b = a <;> simp only [e, if_true, if_false, strip, turn, Prod.mk.injEq] at this ⊢ <;> cases c <;> simp [this.1, this.2]
  have ry : ∀ b c, C.reads (C.go w y) (b, c) = false := fun b c => by
    have := hw y b; rw [hy] at this
    by_cases e : b = a
    · subst e; simp only [if_true, strip, turn, Prod.mk.injEq] at this; cases c <;> simp [this.1, this.2]
    · simp only [e, if_false, strip, Prod.mk.injEq] at this; cases c <;> simp [this.1, this.2, e]
  have L : (∑ p, if C.reads (C.go w z) p = C.reads (C.go w y) p then 0 else V {p}) = V {(a, false)} := by
    rw [Finset.sum_eq_single (a, false)]
    · rw [rz, ry]; simp
    · rintro ⟨b, c⟩ - ne; rw [rz, ry]
      by_cases e : b = a
      · subst e; revert ne; cases c <;> simp
      · simp [e]
    · simp
  have R : (∑ p, if C.reads z p = C.reads y p then 0 else V {p}) = V {(a, true)} := by
    rw [Finset.sum_eq_single (a, true)]
    · rw [hz, hy]; simp
    · rintro p - ne; rw [hz, hy]; simp [ne]
    · simp
  rw [← L, k, R]

/-- **One price.** Strips that run when raw, any of which can come to stand as any other stood. Let any set of records cost anything, so long as none pays you. If costs go by the tally, and raw no bill changes, then every record costs the same. Call it ε. A bill is ε for each record, and nothing else -/
theorem one_price {C : System (Fin n × Bool)} (r : Runs C) (alike : AllAlike C) {V : Finset (Fin n × Bool) → ℝ} (t : ByTally V) (pos : ∀ K, 0 ≤ V K) (h : NoBillChanges V C) :
    ∃ ε, 0 ≤ ε ∧ ∀ K, V K = ε * K.card := by
  classical
  have every := r.1
  have add := prices_add t
  have keep := unlike_keeps t h
  obtain ⟨z, hz⟩ := every fun _ => false
  have sides := sides_cost_alike r t h
  -- one strip and another
  have le : ∀ a a', V {(a, false)} ≤ V {(a', false)} := fun a a' => by
    obtain ⟨w, hw⟩ := alike a a'
    obtain ⟨y, hy⟩ := every fun p => decide (p.1 = a')
    have k := keep w z y
    have R : (∑ p, if C.reads z p = C.reads y p then 0 else V {p}) = V {(a', false)} + V {(a', true)} := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a']
      · rw [Fintype.sum_bool]; simp [hz, hy]; ring
      · intro b _ ne; rw [Fintype.sum_bool]; simp [hz, hy, ne]
      · simp
    have two : ∀ c, C.reads (C.go w z) (a, c) = false ∧ C.reads (C.go w y) (a, c) = true := fun c => by
      have p := hw z; have q := hw y
      simp only [strip, hz, Prod.mk.injEq] at p; simp only [strip, hy, Prod.mk.injEq] at q
      cases c <;> simp [p.1, p.2, q.1, q.2]
    have L : V {(a, false)} + V {(a, true)} ≤ ∑ p, if C.reads (C.go w z) p = C.reads (C.go w y) p then 0 else V {p} := by
      rw [Fintype.sum_prod_type]
      refine le_trans ?_ (Finset.single_le_sum (f := fun b => ∑ c, if C.reads (C.go w z) (b, c) = C.reads (C.go w y) (b, c) then 0 else V {(b, c)}) (fun b _ => Finset.sum_nonneg fun c _ => by split_ifs; exacts [le_rfl, pos _]) (Finset.mem_univ a))
      rw [Fintype.sum_bool]; simp [two]; linarith
    rw [k, R, ← sides, ← sides] at L; linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, fun K => by rw [add, Finset.sum_eq_zero fun p _ => p.1.elim0]; simp⟩
  · refine ⟨V {(⟨0, hn⟩, false)}, pos _, fun K => ?_⟩
    rw [add, Finset.sum_congr rfl (g := fun _ => V {((⟨0, hn⟩ : Fin n), false)}), Finset.sum_const, nsmul_eq_mul, mul_comm]
    rintro ⟨a, c⟩ -
    have e := le_antisymm (le a ⟨0, hn⟩) (le ⟨0, hn⟩ a)
    cases c
    · exact e
    · exact (sides a).symm.trans e

/-- **And then nothing is lost.** If some record costs something, the first sentence follows: a raw step leaves any two states as much alike as they were. It needn't be said beside the price -/
theorem then_nothing_is_lost {C : System (Fin n × Bool)} (r : Runs C) (alike : AllAlike C) {V : Finset (Fin n × Bool) → ℝ} (t : ByTally V) (pos : ∀ K, 0 ≤ V K) (h : NoBillChanges V C) (some_ : ∃ K, V K ≠ 0) :
    (∃ ε, 0 < ε ∧ ∀ K, V K = ε * K.card) ∧ NothingLost C := by
  obtain ⟨ε, hε, e⟩ := one_price r alike t pos h
  obtain ⟨K, hK⟩ := some_
  have ne : ε ≠ 0 := fun z => hK (by rw [e, z, zero_mul])
  refine ⟨⟨ε, lt_of_le_of_ne hε (Ne.symm ne), e⟩, fun s x y => ?_⟩
  have := h s x y
  rw [e, e, kept_card, kept_card] at this
  exact_mod_cast mul_left_cancel₀ ne this

/-- **The occupant:** two strips that run when raw, and can be exchanged -/
def Occupant (C : System (Fin 2 × Bool)) : Prop := Runs C ∧ ∃ w, ∀ x, strip (C.reads (C.go w x)) 0 = strip (C.reads x) 1 ∧ strip (C.reads (C.go w x)) 1 = strip (C.reads x) 0

theorem occupant_alike {C : System (Fin 2 × Bool)} (o : Occupant C) : AllAlike C := by
  obtain ⟨-, w, h⟩ := o
  intro a a'
  by_cases e : a = a'
  · subst e; exact ⟨[], fun _ => rfl⟩
  · refine ⟨w, fun x => ?_⟩
    have : a = 0 ∧ a' = 1 ∨ a = 1 ∧ a' = 0 := by revert a a'; decide
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(h x).1, (h x).2]

/-- **The occupant's price.** Let any set of records cost any number at all. If costs go by the tally, and raw no bill changes, then every record of the occupant costs the same. Call it ε. A bill is ε for each record, and nothing else -/
theorem the_occupants_price {C : System (Fin 2 × Bool)} (o : Occupant C) {V : Finset (Fin 2 × Bool) → ℝ} (t : ByTally V) (h : NoBillChanges V C) : ∃ ε, ∀ K, V K = ε * K.card := by
  classical
  obtain ⟨r, w, hw⟩ := o
  have sides := sides_cost_alike r t h
  obtain ⟨z, hz⟩ := r.1 fun _ => false
  obtain ⟨y, hy⟩ := r.1 fun p => decide (p.1 = 1)
  have k := unlike_keeps t h w z y
  have zz : ∀ p, C.reads (C.go w z) p = false := fun p => by
    obtain ⟨p, q⟩ := hw z; simp only [strip, hz, Prod.mk.injEq] at p q
    rename_i i; obtain ⟨a, c⟩ := i; revert a; rw [Fin.forall_fin_two]; cases c <;> simp [p.1, p.2, q.1, q.2]
  have yy : ∀ p : Fin 2 × Bool, C.reads (C.go w y) p = decide (p.1 = 0) := fun p => by
    obtain ⟨p, q⟩ := hw y; simp only [strip, hy, Prod.mk.injEq] at p q
    rename_i i; obtain ⟨a, c⟩ := i; revert a; rw [Fin.forall_fin_two]; cases c <;> simp at p q ⊢ <;> simp [p.1, p.2, q.1, q.2]
  have e : V {(0, false)} = V {(1, false)} := by
    simp only [zz, yy, hz, hy, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool] at k
    simp at k; linarith [sides 0, sides 1]
  refine ⟨V {(0, false)}, fun K => ?_⟩
  rw [prices_add t, Finset.sum_congr rfl (g := fun _ => V {((0 : Fin 2), false)}), Finset.sum_const, nsmul_eq_mul, mul_comm]
  rintro ⟨a, c⟩ -
  revert a; rw [Fin.forall_fin_two]; cases c
  exacts [⟨rfl, e.symm⟩, ⟨(sides 0).symm, (sides 1).symm.trans e.symm⟩]

/-- **From the occupant.** Two strips that can be exchanged. Records may cost what they like, so long as some of them cost something, and costs go by the tally. Say two things more: raw, no bill changes, and there is one way round. Then every record costs one and the same ε, more than nothing; nothing is lost; and the occupant's steps are those of the model, with every event of the model made of them, with the same share in every state -/
theorem from_the_occupant [Minimal.Stages.Movers] {C : System (Fin 2 × Bool)} (o : Occupant C) (one : OneWay C) {V : Finset (Fin 2 × Bool) → ℝ} (t : ByTally V) (some_ : ∃ K, 0 < V K) (h : NoBillChanges V C) :
    (∃ ε, 0 < ε ∧ ∀ K, V K = ε * K.card) ∧ NothingLost C ∧
    ∃ (w : List C.Step) (m : ℕ) (e : Fin 2 × Bool ≃ Fin m × Bool), 0 < m ∧ (∀ x, shown e (C.reads (C.go w x)) = fun a => Simple.turn (shown e (C.reads x) a)) ∧
      (∀ s, ∃ u : Run m, ∀ x, shown e (C.reads (C.does s x)) = Minimal.Stages.run u (shown e (C.reads x))) ∧
      (∀ x y : Reading m, ∃ u, Own C e u ∧ Minimal.Stages.run u x = y) ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∀ (N : ℕ) (E : Event m), ∃ E' : Event m, (∀ S' ∈ E', ∀ u ∈ S', Own C e u) ∧ ∀ F : State m, share (k ^ 2 * N) E' F = share N E F := by
  obtain ⟨ε, e⟩ := the_occupants_price o t h
  have ε0 : 0 < ε := by
    obtain ⟨K, hK⟩ := some_; rw [e] at hK
    by_contra no; push Not at no
    exact absurd hK (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg no (Nat.cast_nonneg _)))
  have b : NothingLost C := fun s x y => by
    have := h s x y
    rw [e, e, kept_card, kept_card] at this
    exact_mod_cast mul_left_cancel₀ ε0.ne' this
  exact ⟨⟨ε, ε0, e⟩, b, the_strip_makes_the_model (by norm_num) o.1 b one (occupant_alike o)⟩

end Forcing
#print axioms Forcing.one_price
#print axioms Forcing.then_nothing_is_lost
#print axioms Forcing.the_occupants_price
#print axioms Forcing.from_the_occupant
