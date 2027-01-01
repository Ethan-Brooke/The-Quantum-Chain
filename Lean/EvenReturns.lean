/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Fair

/-!
**What it takes for each way an apparatus can stand to come equally often.**
An apparatus has finitely many ways to stand, and each settles an answer. Say that it goes from one time to the next by one fixed change that can be taken back.
1. Each way to stand comes equally often in the long run, from every start, exactly if nothing is kept from one time to the next: no yes or no about how it stands lasts, but one that is the same for all (`equally_often_iff`).
2. One answer comes as often as its part of the ways, from every start, exactly if nothing that is kept says anything of that answer (`one_answer_iff`). This asks less than 1.
Nothing here says that an apparatus is like that.
-/
set_option autoImplicit false
open Filter Topology

namespace Minimal.Even

/-! ## 1. Every way to stand -/

section Often
variable {Λ : Type} [Fintype Λ] [Nonempty Λ]

/-- **nothing is kept from one time to the next:** a yes or no about how it stands that every step leaves as it is says the same of all the ways to stand -/
def NothingKept (f : Equiv.Perm Λ) : Prop := ∀ d : Λ → Bool, (∀ x, d (f x) = d x) → ∀ x y, d x = d y

/-- then from any way to stand it comes to any other -/
theorem comes_to_all {f : Equiv.Perm Λ} (h : NothingKept f) (x y : Λ) : ∃ k : ℕ, f^[k] x = y := by
  classical
  have := h (fun z => decide (f.SameCycle x z)) (fun z => by simp [Equiv.Perm.sameCycle_apply_right]) x y
  have s : f.SameCycle x y := of_decide_eq_true (this.symm.trans (decide_eq_true (Equiv.Perm.SameCycle.refl f x)))
  obtain ⟨k, hk⟩ := s.exists_pow_eq''
  obtain ⟨_, _, e⟩ := hk
  exact ⟨k, by rw [← Equiv.Perm.coe_pow]; exact e⟩

/-- and it has been through all of them, each once, when it is back -/
theorem once_each {f : Equiv.Perm Λ} (h : NothingKept f) (x : Λ) : Function.Bijective fun v : Fin (Fintype.card Λ) => f^[v] x := by
  classical
  have fin : (f^[·] x : ℕ → Λ).Injective → False := fun i => not_injective_infinite_finite _ i
  have per : x ∈ Function.periodicPts f := by
    have := Function.Injective.mem_periodicPts f.injective x
    exact this
  have p0 := Function.minimalPeriod_pos_of_mem_periodicPts per
  set p := Function.minimalPeriod f x with hp
  have sur : Function.Surjective fun v : Fin p => f^[v] x := fun y => by
    obtain ⟨k, e⟩ := comes_to_all h x y
    exact ⟨⟨k % p, Nat.mod_lt _ p0⟩, by simp only; rw [Function.iterate_mod_minimalPeriod_eq, e]⟩
  have inj : Function.Injective fun v : Fin p => f^[v] x := fun a b e => by
    have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod a.2 b.2).mp e
    exact Fin.ext this
  have c : p = Fintype.card Λ := by simpa using Fintype.card_of_bijective ⟨inj, sur⟩
  rw [← c]; exact ⟨inj, sur⟩

theorem back_again {f : Equiv.Perm Λ} (h : NothingKept f) (x : Λ) (j : ℕ) : f^[j % Fintype.card Λ] x = f^[j] x := by
  have b := once_each h x
  have per : f^[Fintype.card Λ] x = x := by
    obtain ⟨v, e⟩ := b.2 (f^[Fintype.card Λ] x)
    simp only at e
    by_contra ne
    have v0 : (v : ℕ) ≠ 0 := fun z => ne (by rw [← e, z]; rfl)
    have lt := v.2
    have e2 : f^[Fintype.card Λ - v] x = x := by
      have : f^[(v : ℕ)] (f^[Fintype.card Λ - v] x) = f^[(v : ℕ)] x := by rw [← Function.iterate_add_apply, show (v : ℕ) + (Fintype.card Λ - v) = Fintype.card Λ by omega, e]
      exact (f.injective.iterate v) this
    have := b.1 (a₁ := ⟨Fintype.card Λ - v, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa using e2)
    simp at this; omega
  conv_rhs => rw [← Nat.mod_add_div j (Fintype.card Λ), Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed per]

/-- **Equally often, exactly if nothing is kept.** That the conditions of an apparatus occur equally often, for an apparatus that goes from each time to the next by one fixed step that can be taken back, is this: no yes or no about how it stands is held from each time to the next -/
theorem equally_often_iff (f : Equiv.Perm Λ) : NothingKept f ↔ ∀ x l, RateOf (fun j => f^[j] x) l (1 / Fintype.card Λ) := by
  classical
  have c0 : 0 < Fintype.card Λ := Fintype.card_pos
  constructor
  · intro h x l
    obtain ⟨v, e⟩ := (once_each h x).2 l
    refine (each_in_turn (Fintype.card Λ) c0 v).congr fun M => ?_
    congr 2
    refine congrArg Finset.card ?_
    ext j
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [← e, ← back_again h x j]
    constructor
    · intro q; rw [← q]
    · intro q; exact (once_each h x).1 q
  · intro h d hd x y
    by_contra ne
    have never : ∀ j, f^[j] x ≠ y := fun j e => ne (by
      have : ∀ j, d (f^[j] x) = d x := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', hd, ih]
      rw [← this j, e])
    have zero : RateOf (fun j => f^[j] x) y 0 := by
      refine tendsto_const_nhds.congr fun M => ?_
      rw [Finset.filter_false_of_mem fun j _ => never j]; simp
    have := rate_one_value zero (h x y)
    have : (0 : ℝ) < 1 / Fintype.card Λ := by positivity
    linarith

end Often

/-! ## 2. One answer -/

section Answer
variable {Λ : Type} [Fintype Λ] [Nonempty Λ] (f : Equiv.Perm Λ) (A : Λ → Prop) [DecidablePred A]

/-- in how many of the times of one full round the answer comes -/
noncomputable def inARound (x : Λ) : ℕ := ∑ v ∈ Finset.range (orderOf f), if A (f^[v] x) then 1 else 0

theorem back_after (x : Λ) : f^[orderOf f] x = x := by rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl

theorem comes_so_often (x : Λ) : Tendsto (fun M : ℕ => (((Finset.range M).filter fun j => A (f^[j] x)).card : ℝ) / M) atTop (𝓝 (inARound f A x / orderOf f)) := by
  have := round_and_round (fun j => A (f^[j] x)) (orderOf f) (orderOf_pos f) fun j => by
    show A (f^[j + orderOf f] x) = A (f^[j] x); rw [Function.iterate_add_apply, back_after]
  convert this using 3; rw [inARound, Finset.card_filter]

theorem lasts (x : Λ) : inARound f A (f x) = inARound f A x := by
  have k : ∀ g : Λ → ℕ, ∑ v ∈ Finset.range (orderOf f), g (f^[v] (f x)) = ∑ v ∈ Finset.range (orderOf f), g (f^[v] x) := fun g => by
    have a := Finset.sum_range_succ (fun v => g (f^[v] x)) (orderOf f)
    have b := Finset.sum_range_succ' (fun v => g (f^[v] x)) (orderOf f)
    simp only [back_after] at a
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id] at b
    omega
  exact k fun y => if A y then 1 else 0

/-- over the ways to stand that a lasting yes or no picks out, the answer comes as often as it is among them -/
theorem over_what_lasts (C : Finset Λ) (hC : ∀ x, f x ∈ C ↔ x ∈ C) : ∑ x ∈ C, inARound f A x = orderOf f * (C.filter A).card := by
  unfold inARound
  rw [Finset.sum_comm]
  have it : ∀ v x, f^[v] x ∈ C ↔ x ∈ C := fun v x => by
    induction v generalizing x with
    | zero => rfl
    | succ v ih => rw [Function.iterate_succ_apply, ih, hC]
  have one : ∀ v, ∑ x ∈ C, (if A (f^[v] x) then 1 else 0) = (C.filter A).card := fun v => by
    rw [Finset.card_filter]
    refine Finset.sum_bij (fun x _ => f^[v] x) (fun x hx => (it v x).2 hx) (fun x _ y _ e => f.injective.iterate v e) (fun y hy => ?_) (fun _ _ => rfl)
    obtain ⟨x, e⟩ := f.surjective.iterate v y
    exact ⟨x, (it v x).1 (by rw [e]; exact hy), e⟩
  simp only [one, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- **2. One answer.** From every start it comes as often as its part of the ways to stand, exactly if every lasting yes or no picks out ways to stand among which it has that same part -/
theorem one_answer_iff : (∀ C : Finset Λ, (∀ x, f x ∈ C ↔ x ∈ C) → (C.filter A).card * Fintype.card Λ = (Finset.univ.filter A).card * C.card) ↔
    ∀ x, Tendsto (fun M : ℕ => (((Finset.range M).filter fun j => A (f^[j] x)).card : ℝ) / M) atTop (𝓝 ((Finset.univ.filter A).card / Fintype.card Λ)) := by
  classical
  have K0 : (0 : ℝ) < orderOf f := by exact_mod_cast orderOf_pos f
  have L0 : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  constructor
  · intro h x
    let C := Finset.univ.filter fun y => inARound f A y = inARound f A x
    have hC : ∀ y, f y ∈ C ↔ y ∈ C := fun y => by simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, lasts]
    have s := over_what_lasts f A C hC
    rw [Finset.sum_congr rfl fun y hy => (Finset.mem_filter.1 hy).2, Finset.sum_const, smul_eq_mul] at s
    have C0 : 0 < C.card := Finset.card_pos.2 ⟨x, by simp [C]⟩
    have k := h C hC
    have e : inARound f A x * Fintype.card Λ = (Finset.univ.filter A).card * orderOf f := by
      refine Nat.eq_of_mul_eq_mul_left C0 ?_
      calc C.card * (inARound f A x * Fintype.card Λ) = (C.card * inARound f A x) * Fintype.card Λ := by ring
        _ = orderOf f * ((C.filter A).card * Fintype.card Λ) := by rw [s]; ring
        _ = _ := by rw [k]; ring
    have := comes_so_often f A x
    rwa [show (inARound f A x : ℝ) / orderOf f = (Finset.univ.filter A).card / Fintype.card Λ by rw [div_eq_div_iff K0.ne' L0.ne']; exact_mod_cast e] at this
  · intro h C hC
    have e : ∀ x, inARound f A x * Fintype.card Λ = (Finset.univ.filter A).card * orderOf f := fun x => by
      have := tendsto_nhds_unique (comes_so_often f A x) (h x)
      rw [div_eq_div_iff K0.ne' L0.ne'] at this; exact_mod_cast this
    have s := over_what_lasts f A C hC
    refine Nat.eq_of_mul_eq_mul_left (orderOf_pos f) ?_
    calc orderOf f * ((C.filter A).card * Fintype.card Λ) = (∑ x ∈ C, inARound f A x) * Fintype.card Λ := by rw [s]; ring
      _ = ∑ x ∈ C, inARound f A x * Fintype.card Λ := Finset.sum_mul _ _ _
      _ = _ := by simp only [e, Finset.sum_const, smul_eq_mul]; ring

end Answer
end Minimal.Even
#print axioms Minimal.Even.equally_often_iff
#print axioms Minimal.Even.one_answer_iff
