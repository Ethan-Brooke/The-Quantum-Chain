/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Rivals

/-!
**A second road to the rings, with no common step asked for.**

In place of the common step: there is a way round, and one mark can be changed with all but one other left alone.
Not shown here: that the system's own steps, merged, then do all that the model does. By a list made with a program they do, up to four marks.
-/

set_option autoImplicit false

namespace Forcing

open Minimal.Stages (Reading Run)

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **5. A way round.** Some comparison of two readings changes sign when the two are exchanged, isn't always nought, and no step changes it -/
def WayRound (C : System S) : Prop := ∃ B : S → S → ℝ, (∀ p q, B p q = - B q p) ∧ (∃ p q, B p q ≠ 0) ∧
  ∀ s x y, table B (C.reads (C.does s x)) (C.reads (C.does s y)) = table B (C.reads x) (C.reads y)

/-- **6. A change here alone.** For any mark, some steps change it, and leave all the rest alone but one other at most -/
def HereAlone (C : System S) : Prop := ∀ p, ∃ (w : List C.Step) (q : S), (∃ x, C.reads (C.go w x) p ≠ C.reads x p) ∧ ∀ x i, i ≠ p → i ≠ q → C.reads (C.go w x) i = C.reads x i

variable {C : System S}

/-- **The way round goes from each mark to one other.** -/
theorem way_round_pairs (h1 : NothingLost C) (every : ∀ o, ∃ x, C.reads x = o) (h3 : OneMeasure C) (h6 : HereAlone C) {B : S → S → ℝ} (anti : ∀ p q, B p q = - B q p) (nz : ∃ p q, B p q ≠ 0)
    (inv : ∀ s x y, table B (C.reads (C.does s x)) (C.reads (C.does s y)) = table B (C.reads x) (C.reads y)) :
    ∃ c : ℝ, 0 < c ∧ ∀ p, ∃ q, B p q * B p q = c ∧ ∀ j, j ≠ q → B p j = 0 := by
  classical
  have ss : ∀ b, sg b * sg b = 1 := fun b => by cases b <;> simp [sg]
  -- rows of it, each against each, are one measure
  let A : S → S → ℝ := fun p q => ∑ r, B p r * B q r
  obtain ⟨c, hc⟩ := h3 A (fun p q => Finset.sum_congr rfl fun r _ => mul_comm _ _) fun s x y => by
    obtain ⟨ρ, t, h⟩ := steps_rearrange h1 every [s]
    have rel := entries every inv ρ t h
    have relA : ∀ p q, A (ρ p) (ρ q) = sg (!t p) * sg (!t q) * A p q := fun p q => by
      show ∑ r, B (ρ p) r * B (ρ q) r = _ * ∑ r, B p r * B q r
      rw [← Equiv.sum_comp ρ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [rel, rel]; linear_combination (sg (!t p) * sg (!t q) * B p r * B q r) * ss (!t r)
    have h' : ∀ x i, C.reads (C.does s x) i = xor (C.reads x (ρ i)) (t i) := h
    have xs : ∀ a b, sg (xor a b) = sg a * sg (!b) := by intro a b; cases a <;> cases b <;> simp [sg]
    rw [table, table, ← Equiv.sum_comp ρ fun p => ∑ q, A p q * sg (C.reads x p) * sg (C.reads y q)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp ρ fun q => A (ρ p) q * sg (C.reads x (ρ p)) * sg (C.reads y q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [relA, h', h', xs, xs]; ring
  have dg : ∀ p, ∑ r, B p r * B p r = c := fun p => by have := hc p p; simpa [A] using this
  have cr : ∀ p q, p ≠ q → ∑ r, B p r * B q r = 0 := fun p q ne => by have := hc p q; simpa [A, ne] using this
  have cpos : 0 < c := by
    obtain ⟨p, q, h⟩ := nz
    rw [← dg p]
    exact lt_of_lt_of_le (mul_self_pos.2 h) (Finset.single_le_sum (f := fun r => B p r * B p r) (fun r _ => mul_self_nonneg _) (Finset.mem_univ q))
  have self : ∀ p, B p p = 0 := fun p => by have := anti p p; linarith
  refine ⟨c, cpos, fun p => ?_⟩
  obtain ⟨w, q, ⟨x, hx⟩, rest⟩ := h6 p
  obtain ⟨ρ, t, h⟩ := steps_rearrange h1 every w
  have rel := entries every inv ρ t h
  -- a mark left alone comes from itself, not turned over
  have still : ∀ i, i ≠ p → i ≠ q → ρ i = i ∧ t i = false := fun i ip iq => by
    obtain ⟨y, hy⟩ := every fun _ => false
    have a := rest y i ip iq; rw [h, hy] at a
    have t0 : t i = false := by simpa using a
    refine ⟨?_, t0⟩
    by_contra ne
    obtain ⟨z, hz⟩ := every fun j => decide (j = i)
    have b := rest z i ip iq; rw [h, hz, t0] at b; simp [ne] at b
  -- the row of `p` is nought but at `q`
  have row : ∀ j, j ≠ q → B p j = 0 := fun j jq => by
    by_cases jp : j = p
    · rw [jp]; exact self p
    obtain ⟨rj, tj⟩ := still j jp jq
    have sj : sg (!t j) = 1 := by rw [tj]; simp [sg]
    by_cases rp : ρ p = p
    · have tp : t p = true := by
        by_contra c'; have c' : t p = false := by simpa using c'
        exact hx (by rw [h, rp, c']; simp)
      have := rel p j; rw [rp, rj, sj, tp] at this; simp [sg] at this; linarith
    · -- `p` and `q` are exchanged
      have rpq : ρ p = q := by
        by_contra ne
        exact rp (ρ.injective (still (ρ p) rp ne).1)
      have pq : p ≠ q := fun e => rp (by rw [rpq, e])
      have rq : ρ q = p := by
        by_contra ne
        by_cases e : ρ q = q
        · exact pq (ρ.injective (rpq.trans e.symm))
        · have := ρ.injective (still (ρ q) ne e).1; exact e this
      have a := rel p j; have b := rel q j
      rw [rpq, rj, sj, mul_one] at a; rw [rq, rj, sj, mul_one] at b
      by_cases st : t p = t q
      · -- then the rows of `p` and `q` are one, up to sign, and can't stand across one another
        exfalso
        have k := rel p q; rw [rpq, rq, st, ss, one_mul, anti] at k
        have z : B p q = 0 := by linarith
        have rows : ∀ i, B q i = sg (!t p) * B p i := fun i => by
          by_cases ip : i = p
          · rw [ip, self, mul_zero, anti, z, neg_zero]
          by_cases iq : i = q
          · rw [iq, self, z, mul_zero]
          obtain ⟨ri, ti⟩ := still i ip iq
          have := rel p i; rw [rpq, ri, ti] at this; simpa [sg] using this
        have := cr p q pq
        simp only [rows] at this
        have e : ∑ r, B p r * (sg (!t p) * B p r) = sg (!t p) * c := by rw [← dg p, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        rw [e] at this
        rcases mul_eq_zero.1 this with u | u
        · exact absurd u (by cases t p <;> simp [sg])
        · linarith
      · have : sg (!t q) = - sg (!t p) := by revert st; cases t p <;> cases t q <;> simp [sg]
        rw [a, this] at b
        linear_combination (1/2) * b - (1/2) * B p j * ss (!t p)
  refine ⟨q, ?_, row⟩
  have := dg p
  rwa [Finset.sum_eq_single q (fun j _ jq => by rw [row j jq, zero_mul]) (by simp)] at this

variable [Minimal.Stages.Movers]

/-- **Rings, by the second road.** Nothing is lost, everything can be reached, there is one measure and a way round, and any mark can be changed with all but one other left alone. Then the marks are the outputs of `n` rings, and every step turns rings and exchanges rings -/
theorem rings_by_the_way_round (h1 : NothingLost C) (every : ∀ o, ∃ x, C.reads x = o) (h3 : OneMeasure C) (h5 : WayRound C) (h6 : HereAlone C) :
    ∃ (n : ℕ) (e : S ≃ Fin n × Bool), 0 < n ∧ ∀ s, ∃ u : Run n, ∀ x, shown e (C.reads (C.does s x)) = Minimal.Stages.run u (shown e (C.reads x)) := by
  classical
  obtain ⟨B, anti, nz, inv⟩ := h5
  obtain ⟨c, cpos, hq⟩ := way_round_pairs h1 every h3 h6 anti nz inv
  choose π hπ row using hq
  have ne0 : ∀ p, B p (π p) ≠ 0 := fun p e => by have := hπ p; rw [e] at this; linarith
  have uniq : ∀ p j, B p j ≠ 0 → j = π p := fun p j h => by by_contra ne; exact h (row p j ne)
  have back : ∀ p, π (π p) = p := fun p => (uniq (π p) p (by rw [anti]; exact neg_ne_zero.2 (ne0 p))).symm
  let P : Equiv.Perm S := ⟨π, π, back, back⟩
  let τ : S → Bool := fun p => decide (B p (π p) < 0)
  have over : ∀ p, τ (π p) = !τ p := fun p => by
    simp only [τ, back]; rw [anti (π p) p]
    rcases lt_or_gt_of_ne (ne0 p) with l | l
    · simp [l, le_of_lt l]
    · simp [l, not_lt.2 (le_of_lt l)]
  have size : ∀ p q, |B p (π p)| = |B q (π q)| := fun p q => by rw [← sq_eq_sq_iff_abs_eq_abs, pow_two, pow_two, hπ, hπ]
  -- the same system on readings, with the way round itself as one step more
  let g : C.Step → (S → Bool) → S → Bool := fun s o i => xor (o ((steps_rearrange h1 every [s]).choose i)) ((steps_rearrange h1 every [s]).choose_spec.choose i)
  have hg : ∀ s x, C.reads (C.does s x) = g s (C.reads x) := fun s x => funext fun i => (steps_rearrange h1 every [s]).choose_spec.choose_spec x i
  let D : System S := { X := S → Bool, reads := id, Step := Option C.Step, does := fun s o => match s with | none => fun i => xor (o (π i)) (τ i) | some s => g s o }
  have d1 : NothingLost D := fun s x y => by
    rcases s with _ | s
    · exact keeps_of P τ (fun _ => rfl) (fun _ => rfl)
    · exact keeps_of _ _ (fun _ => rfl) (fun _ => rfl)
  have with_ : ∀ s o i, g s (fun i => xor (o (π i)) (τ i)) i = xor (g s o (π i)) (τ i) := fun s o i => by
    set ρ := (steps_rearrange h1 every [s]).choose with hρ
    set t := (steps_rearrange h1 every [s]).choose_spec.choose with ht
    have h : ∀ x i, C.reads (C.go [s] x) i = xor (C.reads x (ρ i)) (t i) := (steps_rearrange h1 every [s]).choose_spec.choose_spec
    have rel := entries every inv ρ t h
    have sg0 : ∀ b, sg b ≠ 0 := fun b => by cases b <;> simp [sg]
    have goes : π (ρ i) = ρ (π i) := (uniq (ρ i) (ρ (π i)) (by rw [rel]; exact mul_ne_zero (mul_ne_zero (sg0 _) (sg0 _)) (ne0 i))).symm
    have sign : xor (τ (ρ i)) (t i) = xor (t (π i)) (τ i) := by
      have r := rel i (π i); rw [← goes] at r
      have hi := ne0 i
      simp only [τ, r]
      rcases lt_or_gt_of_ne hi with l | l <;> cases t i <;> cases t (π i) <;> simp [sg, l, not_lt.2 (le_of_lt l), le_of_lt l]
    show xor (xor (o (π (ρ i))) (τ (ρ i))) (t i) = xor (xor (o (ρ (π i))) (t (π i))) (τ i)
    rw [goes, Bool.xor_assoc, sign, Bool.xor_assoc]
  have d4 : HalfWay D [none] := by
    refine ⟨fun s x => ?_, fun x i => ?_⟩
    · rcases s with _ | s
      · rfl
      · funext i; exact (with_ s x i).symm
    · show xor (xor (x (π (π i))) (τ (π i))) (τ i) = !x i
      rw [back, over]; cases x i <;> cases τ i <;> rfl
  have ev : ∀ o, ∃ x, D.reads x = o := fun o => ⟨o, rfl⟩
  obtain ⟨n, e, he⟩ := rings d1 ev d4
  obtain ⟨p, -⟩ := nz
  refine ⟨n, e, Nat.pos_of_ne_zero fun h => by subst h; exact (e p).1.elim0, fun s => ?_⟩
  obtain ⟨u, hu⟩ := steps_are_runs d1 ev d4 e he [some s]
  exact ⟨u, fun x => by rw [hg]; exact hu (C.reads x)⟩

end Forcing
#print axioms Forcing.rings_by_the_way_round
