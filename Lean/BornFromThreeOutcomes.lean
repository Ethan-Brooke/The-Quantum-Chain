/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import BornFromOneSymmetry

/-!
**Born's rule from experiments with three outcomes.**
`BornFromOneSymmetry.lean` requires the symmetry of all experiments. Here it is required only of experiments with at most `M` outcomes. An outcome is counted whether or not it leaves anything.
1. For `M ≥ 3` every frequency in these experiments converges to its weight (`born_up_to`).
2. Conversely, where the frequencies in these experiments converge to their weights, the symmetry holds for them (`and_back_up_to`). At each `M ≥ 3` the two are therefore equivalent (`just_when_up_to`).
3. Two outcomes are not enough (`two_are_not_enough`).
How it is proved: how often an outcome occurs depends only on the squared norms that are left (`by_norms`). Strips with equal amplitudes are divided into three blocks, in three orders. All three leave the same, so that the shares are additive in the number of strips (`F_three`), and hence proportional to it. Outcomes that leave nothing need no separate treatment, since a block may be empty.
-/
set_option autoImplicit false
open Matrix Complex Filter Topology
open scoped ComplexOrder

namespace Minimal.ThreeOutcomes
open Simple (Bits turn Step step steps score self done zs z val Ms Joined share ρ A)
variable {n n' : ℕ} {m : ℕ → ℕ}

/-! ## 1. The two statements -/

/-- **Outcomes with which the same is left occur equally often, in experiments with at most `M` outcomes.** Both experiments may be continued, as long as the longer ones have at most `M` outcomes too -/
def EquallyOftenUpTo (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)) (M : ℕ) (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) : Prop :=
  ∀ {n n' : ℕ} {T' T : Trial n} {U' U : Trial n'} {a' : Asked σ T'} {a : Asked σ T} {b' : Asked σ U'} {b : Asked σ U} {π : T'.ι → T.ι} {π' : U'.ι → U.ι} (β : T.ι ≃ U.ι),
    Through σ a' a π → Through σ b' b π' → Fintype.card T'.ι ≤ M → Fintype.card U'.ι ≤ M → Alike T U β →
      ∀ i, Tendsto (fun N => LongRun.soFar (fun j => π (comes a' j)) i N - LongRun.soFar (fun j => π' (comes b' j)) (β i) N) atTop (𝓝 0)

/-- **Born's rule for experiments with at most `M` outcomes** -/
def BornUpTo (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)) (M : ℕ) (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) : Prop :=
  ∀ {n : ℕ} {T : Trial n} (a : Asked σ T), Fintype.card T.ι ≤ M → ∀ i : T.ι, RateOf (comes a) i (shareOf T i)

/-! ## 2. Numbers of strips -/

/-- strips can be divided into blocks of any given sizes -/
theorem blocks {ι : Type} [Fintype ι] [DecidableEq ι] (k : ι → ℕ) (N : ℕ) (h : ∑ i, k i = N) : ∃ γ : Fin N → ι, ∀ i, (Finset.univ.filter fun s => γ s = i).card = k i := by
  subst h
  have card : Fintype.card (Σ i, Fin (k i)) = ∑ i, k i := by simp
  let f : (Σ i, Fin (k i)) ≃ Fin (∑ i, k i) := Fintype.equivFinOfCardEq card
  refine ⟨fun s => (f.symm s).1, fun i => ?_⟩
  have : (Finset.univ.filter fun s => (f.symm s).1 = i) = (Finset.univ : Finset (Fin (k i))).map ⟨fun a => f ⟨i, a⟩, fun a b e => by simpa using e⟩ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hs
      obtain ⟨⟨j, b⟩, rfl⟩ := f.surjective s
      rw [Equiv.symm_apply_apply] at hs
      obtain rfl : j = i := hs
      exact ⟨b, rfl⟩
    · rintro ⟨a, rfl⟩; show (f.symm (f ⟨i, a⟩)).1 = i; rw [Equiv.symm_apply_apply]
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- the first `k` strips are `k` -/
theorem first_ones {N k : ℕ} (h : k ≤ N) : (Finset.univ.filter fun s : Fin N => (s : ℕ) < k).card = k := by
  rw [← Finset.card_map Fin.valEmbedding, show (Finset.univ.filter fun s : Fin N => (s : ℕ) < k).map Fin.valEmbedding = Finset.range k from ?_, Finset.card_range]
  ext s; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
  exact ⟨fun ⟨r, hr, e⟩ => e ▸ hr, fun h' => ⟨⟨s, by omega⟩, h', rfl⟩⟩

/-- `N` strips with equal amplitudes -/
noncomputable def even (N : ℕ) : List (Bits N) := heap fun _ => ⟨1, 1⟩
theorem even_num {N : ℕ} (s : Fin N) : normSq (zs (even N) s) = 8 := by
  rw [even, heap_num, normSq_mul, normSq_g]
  rw [show ((⟨1, 1⟩ : GaussianInt).norm : ℝ) = 2 by simp [Zsqrtd.norm]]; norm_num
theorem even_live {N : ℕ} (hN : 0 < N) : self (even N) ≠ 0 := fun h => by
  have := self_sum (even N)
  rw [h, Finset.sum_congr rfl fun s _ => even_num s] at this
  have p : (0 : ℝ) < N := by exact_mod_cast hN
  simp at this; linarith

/-- what is left at a block of strips -/
theorem self_block {N : ℕ} (H : List (Bits N)) (q : Fin N → Prop) [DecidablePred q] (c : ℕ) (h : ∀ s, normSq (zs H s) = if q s then (c : ℝ) else 0) :
    (self H : ℝ) = c / 2 * (Finset.univ.filter q).card := by
  rw [self_sum, Finset.sum_congr rfl fun s _ => h s, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring

/-! ## 3. Equal amplitudes, divided into blocks -/

section blocks
variable {σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)}

/-- a question with two answers, asked of `N` strips with equal amplitudes -/
noncomputable abbrev T1 (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)) (N : ℕ) (Q : Fin N → Bool) : Trial N := Trial.next σ ⟨Unit, inferInstance, fun _ => even N⟩ (fun _ => Bool) (fun _ => Q) fun _ => [[]]
noncomputable def a1 {N : ℕ} (hN : 0 < N) (Q : Fin N → Bool) : Asked σ (T1 σ N Q) := .next (.start (even N) (even_live hN)) (fun _ => Bool) (fun _ => Q) (fun _ => [[]]) 1 le_rfl fun _ => keeps_one σ

theorem T1_num {N : ℕ} (Q : Fin N → Bool) (p : (T1 σ N Q).ι) (s : Fin N) : zs ((T1 σ N Q).left p) s = if Q s = p.2 then 2 * zs (even N) s else 0 := by
  show zs (group Q p.2 (done (σ N) [[]] (even N))) s = _; rw [group_num, done_one]
theorem T1_self {N : ℕ} (Q : Fin N → Bool) (p : (T1 σ N Q).ι) : (self ((T1 σ N Q).left p) : ℝ) = 16 * (Finset.univ.filter fun s => Q s = p.2).card := by
  rw [self_block _ (fun s => Q s = p.2) 32 fun s => by rw [T1_num]; split_ifs; exacts [by rw [normSq_mul, even_num]; norm_num, map_zero _]]; push_cast; ring
theorem T1_card {N : ℕ} (Q : Fin N → Bool) : Fintype.card (T1 σ N Q).ι = 2 :=
  (Fintype.card_congr (⟨fun p => p.2, fun b => ⟨(), b⟩, fun _ => rfl, fun _ => rfl⟩ : (Σ _ : Unit, Bool) ≃ Bool)).trans Fintype.card_bool

/-- the weights of the two answers -/
theorem T1_share {N : ℕ} (Q : Fin N → Bool) (p : (T1 σ N Q).ι) : shareOf (T1 σ N Q) p = (Finset.univ.filter fun s => Q s = p.2).card / N := by
  have all : ∑ p, (self ((T1 σ N Q).left p) : ℝ) = 16 * N := by
    refine (Finset.sum_congr rfl fun p _ => T1_self (σ := σ) Q p).trans ?_
    refine (Fintype.sum_sigma fun p : (Σ _ : Unit, Bool) => 16 * ((Finset.univ.filter fun s => Q s = p.2).card : ℝ)).trans ?_
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (fun s => Q s = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at this
    rw [Fintype.sum_unique, Fintype.sum_bool, ← mul_add]; exact_mod_cast congrArg (16 * ·) this
  rw [shareOf, all, T1_self, mul_div_mul_left _ _ (by norm_num)]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- first it is asked whether the block is one of those with `P`, and then which of them -/
abbrev κ2 (N : ℕ) (γ : Fin N → ι) (P : ι → Bool) : (T1 σ N fun s => P (γ s)).ι → Type := fun p => {j : ι // P j = p.2}
noncomputable def γ2 {N : ℕ} (γ : Fin N → ι) (P : ι → Bool) (hP : ∀ b, ∃ j, P j = b) : ∀ p, Fin N → κ2 (σ := σ) N γ P p := fun p s => if h : P (γ s) = p.2 then ⟨γ s, h⟩ else ⟨(hP p.2).choose, (hP p.2).choose_spec⟩
noncomputable abbrev T2 (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)) (N : ℕ) (γ : Fin N → ι) (P : ι → Bool) (hP : ∀ b, ∃ j, P j = b) : Trial N := (T1 σ N fun s => P (γ s)).next σ (κ2 N γ P) (γ2 γ P hP) fun _ => [[]]
noncomputable def a2 {N : ℕ} (hN : 0 < N) (γ : Fin N → ι) (P : ι → Bool) (hP : ∀ b, ∃ j, P j = b) : Asked σ (T2 σ N γ P hP) := .next (a1 hN fun s => P (γ s)) (κ2 N γ P) (γ2 γ P hP) (fun _ => [[]]) 1 le_rfl fun _ => keeps_one σ

/-- its outcomes are the blocks -/
def β2 (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)) (N : ℕ) (γ : Fin N → ι) (P : ι → Bool) (hP : ∀ b, ∃ j, P j = b) : ι ≃ (T2 σ N γ P hP).ι where
  toFun j := ⟨⟨(), P j⟩, ⟨j, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨u, b⟩, ⟨j, h⟩⟩; obtain rfl : P j = b := h; rfl

theorem T2_self {N : ℕ} (γ : Fin N → ι) (P : ι → Bool) (hP : ∀ b, ∃ j, P j = b) (j : ι) : (self ((T2 σ N γ P hP).left (β2 σ N γ P hP j)) : ℝ) = 64 * (Finset.univ.filter fun s => γ s = j).card := by
  have num : ∀ s, zs ((T2 σ N γ P hP).left (β2 σ N γ P hP j)) s = if γ s = j then 4 * zs (even N) s else 0 := fun s => by
    show zs (group (γ2 (σ := σ) γ P hP ⟨(), P j⟩) ⟨j, rfl⟩ (done (σ N) [[]] ((T1 σ N fun s => P (γ s)).left ⟨(), P j⟩))) s = _
    rw [group_num, done_one]
    refine (congrArg (fun v : ℂ => if γ2 (σ := σ) γ P hP ⟨(), P j⟩ s = ⟨j, rfl⟩ then 2 * v else 0) (T1_num (σ := σ) (fun s => P (γ s)) ⟨(), P j⟩ s)).trans ?_
    show (if γ2 (σ := σ) γ P hP ⟨(), P j⟩ s = ⟨j, rfl⟩ then 2 * (if P (γ s) = P j then 2 * zs (even N) s else 0) else 0) = _
    by_cases h : γ s = j
    · have : γ2 (σ := σ) γ P hP ⟨(), P j⟩ s = ⟨j, rfl⟩ := by unfold γ2; rw [dif_pos (by rw [h])]; exact Subtype.ext h
      rw [if_pos this, if_pos h, if_pos (by rw [h])]; ring
    · rw [if_neg h]
      by_cases q : P (γ s) = P j
      · have : γ2 (σ := σ) γ P hP ⟨(), P j⟩ s ≠ ⟨j, rfl⟩ := by unfold γ2; rw [dif_pos q]; exact fun e => h (congrArg Subtype.val e)
        rw [if_neg this]
      · rw [if_neg q]; simp
  rw [self_block _ (fun s => γ s = j) 128 fun s => by rw [num]; split_ifs; exacts [by rw [normSq_mul, even_num]; norm_num, map_zero _]]; push_cast; ring
end blocks

/-! ## 4. Shares -/

section along
variable [LongRun.Along] (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n))

/-- **Shares, where the symmetry is required of experiments with at most `M` outcomes only** -/
structure Few (M : ℕ) where
  comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι
  settled : ∀ {n : ℕ} {T : Trial n} (a : Asked σ T) (i : T.ι), ∃ q, LongRun.RateOf (comes a) i q
  fact : ∀ {n n' : ℕ} {T' T : Trial n} {U' U : Trial n'} {a' : Asked σ T'} {a : Asked σ T} {b' : Asked σ U'} {b : Asked σ U} {π : T'.ι → T.ι} {π' : U'.ι → U.ι} (β : T.ι ≃ U.ι),
    Through σ a' a π → Through σ b' b π' → Fintype.card T'.ι ≤ M → Fintype.card U'.ι ≤ M → Alike T U β → ∀ i q, LongRun.RateOf (fun j => π (comes a' j)) i q → LongRun.RateOf (fun j => π' (comes b' j)) (β i) q

namespace Few
variable {σ} {M : ℕ} (w : Few σ M)

noncomputable def often {T : Trial n} (a : Asked σ T) (i : T.ι) : ℝ := (w.settled a i).choose
theorem often_is {T : Trial n} (a : Asked σ T) (i : T.ι) : LongRun.RateOf (w.comes a) i (w.often a i) := (w.settled a i).choose_spec

theorem often_one {T : Trial n} (a : Asked σ T) : ∑ i, w.often a i = 1 := LongRun.rates_one (w.often_is a)

/-- outcomes with which the same is left have equal shares -/
theorem often_alike {T : Trial n} {U : Trial n'} (a : Asked σ T) (b : Asked σ U) (β : T.ι ≃ U.ι) (few : Fintype.card T.ι ≤ M) (h : Alike T U β) (i : T.ι) : w.often a i = w.often b (β i) :=
  LongRun.rate_one_value (w.fact β (.here a) (.here b) few ((Fintype.card_congr β).symm.le.trans few) h i _ (w.often_is a i)) (w.often_is b (β i))

omit [LongRun.Along] in
theorem same_trial (T : Trial n) : Alike T T (Equiv.refl _) := alike_of_num T T _ id (fun _ _ h => h) 1 1 le_rfl le_rfl (fun _ _ => rfl) fun _ t h => absurd rfl (h t)

/-- the share of an outcome is the sum of the shares of its continuations -/
theorem often_stays {T : Trial n} (a : Asked σ T) (κ : T.ι → Type) [∀ i, Fintype (κ i)] (γ : ∀ i, Fin n → κ i) (S : T.ι → List (List (Step n (m n)))) (c : ℕ) (hc : 1 ≤ c) (hS : ∀ i, KeepsTheTable σ (S i) c)
    (few : Fintype.card T.ι ≤ M) (few' : Fintype.card (T.next σ κ γ S).ι ≤ M) (i : T.ι) :
    ∑ k, w.often (.next a κ γ S c hc hS) ⟨i, k⟩ = w.often a i := by
  classical
  let a' : Asked σ (T.next σ κ γ S) := .next a κ γ S c hc hS
  have h1 : LongRun.RateOf (fun j => (w.comes a' j).1) i (w.often a i) := w.fact (Equiv.refl _) (.here a) (.on (.here a) κ γ S c hc hS) few few' (same_trial T) i _ (w.often_is a i)
  have h2 := LongRun.rates_under (w.often_is a') (fun p => p.1) i
  rw [LongRun.rate_one_value h1 h2]
  exact (sum_fst (κ := κ) (fun p => w.often a' p) i).symm

omit [LongRun.Along] in
theorem card_unit (T : Trial n) (S : T.ι → List (List (Step n (m n)))) : Fintype.card (T.next σ (fun _ => Unit) (fun _ _ => ()) S).ι = Fintype.card T.ι :=
  Fintype.card_congr (⟨fun p => p.1, fun i => ⟨i, ()⟩, fun _ => rfl, fun _ => rfl⟩ : (Σ _ : T.ι, Unit) ≃ T.ι)

/-- operations after an outcome do not change its share -/
theorem often_unit {T : Trial n} (a : Asked σ T) (S : T.ι → List (List (Step n (m n)))) (c : ℕ) (hc : 1 ≤ c) (hS : ∀ i, KeepsTheTable σ (S i) c) (few : Fintype.card T.ι ≤ M) (i : T.ι) :
    w.often (.next a (fun _ => Unit) (fun _ _ => ()) S c hc hS) ⟨i, ()⟩ = w.often a i := by
  rw [← w.often_stays a (fun _ => Unit) (fun _ _ => ()) S c hc hS few ((card_unit T S).le.trans few) i]; simp

theorem by_norms_le (hσ : ∀ n, Joined (σ n)) {k : ℕ} {T : Trial n} {U : Trial (n + k)} (a : Asked σ T) (b : Asked σ U) (β : T.ι ≃ U.ι) (few : Fintype.card T.ι ≤ M)
    (c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) (e : ∀ i, (c : ℝ) ^ 2 * self (U.left (β i)) = (d : ℝ) ^ 2 * self (T.left i)) (i : T.ι) : w.often a i = w.often b (β i) := by
  classical
  have few' : Fintype.card U.ι ≤ M := (Fintype.card_congr β).symm.le.trans few
  -- multiply by `2c`
  let U1 := U.next σ (fun _ => Unit) (fun _ _ => ()) fun _ => List.replicate c []
  let b1 : Asked σ U1 := .next b (fun _ => Unit) (fun _ _ => ()) (fun _ => List.replicate c []) c hc fun _ => World.keeps_again c
  have few1 : Fintype.card U1.ι ≤ M := (card_unit U _).le.trans few'
  have U1_num : ∀ (p : U1.ι) t, zs (U1.left p) t = 2 * (c * zs (U.left p.1) t) := fun p t => by
    show zs (group (fun _ => ()) p.2 (done (σ _) (List.replicate c []) (U.left p.1))) t = _
    rw [group_num, if_pos rfl, Simple.done_is, show Ms (σ (n + k)) (List.replicate c []) = (c : ℂ) • 1 by simp [Ms, Simple.M, Nat.cast_smul_eq_nsmul], smul_mulVec, one_mulVec]; rfl
  -- what the other leaves, on the first `n` strips
  choose g hg using fun j : T.ι => whole (T.left j)
  let J : U1.ι → List (Bits (n + k)) := fun p => heap (Fin.addCases (fun r => (d : GaussianInt) * g (β.symm p.1) r) fun _ => 0)
  have J1 : ∀ (p : U1.ι) r, zs (J p) (Fin.castAdd k r) = 2 * (d * zs (T.left (β.symm p.1)) r) := fun p r => by
    show zs (heap _) _ = _
    rw [heap_num, Fin.addCases_left, map_mul, map_natCast, hg]
  have J2 : ∀ (p : U1.ι) r, zs (J p) (Fin.natAdd n r) = 0 := fun p r => by
    show zs (heap _) _ = _
    rw [heap_num, Fin.addCases_right, map_zero, mul_zero]
  have same : ∀ p : U1.ι, self (U1.left p) = self (J p) := fun p => by
    have h := e (β.symm p.1)
    rw [Equiv.apply_symm_apply, self_sum, self_sum] at h
    have l : ∑ t, normSq (zs (U1.left p) t) = normSq 2 * (c : ℝ) ^ 2 * ∑ t, normSq (zs (U.left p.1) t) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by rw [U1_num, normSq_mul, normSq_mul, normSq_natCast]; ring
    have r : ∑ t, normSq (zs (J p) t) = normSq 2 * (d : ℝ) ^ 2 * ∑ r, normSq (zs (T.left (β.symm p.1)) r) := by
      rw [Fin.sum_univ_add, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin k))) fun r _ => by rw [J2, map_zero], add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [J1, normSq_mul, normSq_mul, normSq_natCast]; ring
    have : (self (U1.left p) : ℝ) = self (J p) := by
      rw [self_sum, self_sum, l, r]; linear_combination normSq 2 * h
    exact_mod_cast this
  obtain ⟨S, c', hc', hS, hJ⟩ := World.carry_many (hσ _) U1.left J same
  let up : U.ι → U1.ι := fun u => ⟨u, ()⟩
  let U2 := U1.next σ (fun _ => Unit) (fun _ _ => ()) S
  let b2 : Asked σ U2 := .next b1 (fun _ => Unit) (fun _ _ => ()) S c' hc' hS
  let β' : T.ι ≃ U2.ι := ⟨fun j => ⟨⟨β j, ()⟩, ()⟩, fun p => β.symm p.1.1, fun j => β.symm_apply_apply j, fun p => congrArg (fun v : U.ι => (⟨⟨v, ()⟩, ()⟩ : U2.ι)) (β.apply_symm_apply p.1.1)⟩
  have num : ∀ j t, zs (U2.left (β' j)) t = 2 * (c' * zs (J (up (β j))) t) := fun j t => by
    show zs (group (fun _ => ()) () (done (σ _) (S (up (β j))) (U1.left (up (β j))))) t = _
    rw [group_num, if_pos rfl, hJ]
  have al : Alike T U2 β' := by
    refine alike_of_num T U2 β' (Fin.castAdd k) (Fin.castAdd_injective _ _) 1 (4 * c' * d) le_rfl (Nat.mul_pos (by omega) hd) (fun j r => ?_) fun j t ht => ?_
    · rw [num, J1]; show ((1 : ℕ) : ℂ) * (2 * (c' * (2 * (d * zs (T.left (β.symm (β j))) r)))) = _
      rw [Equiv.symm_apply_apply]; push_cast; ring
    · rw [num]
      refine Fin.addCases (motive := fun t => (∀ r, t ≠ Fin.castAdd k r) → 2 * ((c' : ℂ) * zs (J (up (β j))) t) = 0) (fun r h => absurd rfl (h r)) (fun r _ => by rw [J2]; simp) t ht
  rw [w.often_alike a b2 β' few al i]
  exact (w.often_unit b1 S c' hc' hS few1 ⟨β i, ()⟩).trans (w.often_unit b (fun _ => List.replicate c []) c hc (fun _ => World.keeps_again c) few' (β i))

/-- **How often an outcome occurs depends only on the squared norms that are left,** in experiments with at most `M` outcomes, on any numbers of strips and up to a common factor -/
theorem by_norms (hσ : ∀ n, Joined (σ n)) {T : Trial n} {U : Trial n'} (a : Asked σ T) (b : Asked σ U) (β : T.ι ≃ U.ι) (few : Fintype.card T.ι ≤ M)
    (c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) (e : ∀ i, (c : ℝ) ^ 2 * self (U.left (β i)) = (d : ℝ) ^ 2 * self (T.left i)) (i : T.ι) : w.often a i = w.often b (β i) := by
  rcases le_total n n' with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact w.by_norms_le hσ a b β few c d hc hd e i
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have := w.by_norms_le hσ b a β.symm ((Fintype.card_congr β).symm.le.trans few) d c hd hc (fun j => by have := e (β.symm j); rw [Equiv.apply_symm_apply] at this; exact this.symm) (β i)
    rw [Equiv.symm_apply_apply] at this; exact this.symm

/-! ## 5. The share of a number of strips -/

/-- the share of `k` strips out of `N` with equal amplitudes, when it is asked whether it is one of them -/
noncomputable def F {N : ℕ} (hN : 0 < N) (k : ℕ) : ℝ := w.often (a1 (σ := σ) hN fun s => decide ((s : ℕ) < k)) ⟨(), true⟩

/-- which strips they are makes no difference -/
theorem F_is (hσ : ∀ n, Joined (σ n)) (hM : 3 ≤ M) {N : ℕ} (hN : 0 < N) (Q : Fin N → Bool) : w.often (a1 (σ := σ) hN Q) ⟨(), true⟩ = w.F hN (Finset.univ.filter fun s => Q s = true).card := by
  have le : (Finset.univ.filter fun s => Q s = true).card ≤ N := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N)) fun s => Q s = true
  have no : ∀ Q : Fin N → Bool, (Finset.univ.filter fun s => Q s = false).card = N - (Finset.univ.filter fun s => Q s = true).card := fun Q => by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (fun s => Q s = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at this; omega
  have yes : (Finset.univ.filter fun s : Fin N => decide ((s : ℕ) < (Finset.univ.filter fun s => Q s = true).card) = true).card = (Finset.univ.filter fun s => Q s = true).card := by
    simp only [decide_eq_true_eq]; exact first_ones le
  refine w.by_norms hσ (a1 hN Q) (a1 hN _) (Equiv.refl (Σ _ : Unit, Bool)) (by rw [T1_card]; omega) 1 1 le_rfl le_rfl (fun p => ?_) ⟨(), true⟩
  congr 1
  refine (T1_self (σ := σ) (fun s : Fin N => decide ((s : ℕ) < (Finset.univ.filter fun s => Q s = true).card)) p).trans (Eq.trans ?_ (T1_self (σ := σ) Q p).symm)
  obtain ⟨_, b⟩ := p
  cases b
  · show 16 * (((Finset.univ.filter fun s : Fin N => _ = false).card : ℕ) : ℝ) = 16 * (((Finset.univ.filter fun s : Fin N => Q s = false).card : ℕ) : ℝ)
    rw [no, no, yes]
  · exact congrArg (fun x : ℕ => 16 * (x : ℝ)) yes

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The share of some outcomes together is that of all their strips.** Let an experiment have the outcomes `ι`, and let the squared norms that it leaves be as the sizes of the blocks. Ask first whether it is one of the outcomes with `P` -/
theorem together (hσ : ∀ n, Joined (σ n)) (hM : 3 ≤ M) {T : Trial n} (a : Asked σ T) (β : ι ≃ T.ι) (few : Fintype.card ι ≤ M) {N : ℕ} (hN : 0 < N) (γ : Fin N → ι) (d : ℕ) (hd : 1 ≤ d)
    (e : ∀ j, 64 * ((Finset.univ.filter fun s => γ s = j).card : ℝ) = (d : ℝ) ^ 2 * self (T.left (β j))) (P : ι → Bool) (hP : ∀ b, ∃ j, P j = b) :
    ∑ j with P j = true, w.often a (β j) = w.F hN (∑ j with P j = true, (Finset.univ.filter fun s => γ s = j).card) := by
  have fewT : Fintype.card T.ι ≤ M := (Fintype.card_congr β).symm.le.trans few
  have few2 : Fintype.card (T2 σ N γ P hP).ι ≤ M := (Fintype.card_congr (β2 σ N γ P hP)).symm.le.trans few
  have one : ∀ j, w.often a (β j) = w.often (a2 (σ := σ) hN γ P hP) (β2 σ N γ P hP j) := fun j => by
    have := w.by_norms hσ a (a2 (σ := σ) hN γ P hP) (β.symm.trans (β2 σ N γ P hP)) fewT 1 d le_rfl hd (fun i => by
      rw [Equiv.trans_apply, T2_self, Nat.cast_one, one_pow, one_mul, e, Equiv.apply_symm_apply]) (β j)
    rw [Equiv.trans_apply, Equiv.symm_apply_apply] at this; exact this
  have size : ∑ j with P j = true, (Finset.univ.filter fun s => γ s = j).card = (Finset.univ.filter fun s => P (γ s) = true).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun s => P (γ s) = true) (f := γ) (t := Finset.univ.filter fun j => P j = true) fun s hs => by simpa using hs]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨by rw [h]; exact hj, h⟩, fun h => h.2⟩
  rw [size, ← w.F_is hσ hM hN fun s => P (γ s)]
  refine Eq.trans ?_ (w.often_stays (a1 (σ := σ) hN fun s => P (γ s)) (κ2 N γ P) (γ2 γ P hP) (fun _ => [[]]) 1 le_rfl (fun _ => keeps_one σ) (by rw [T1_card]; omega) few2 ⟨(), true⟩)
  refine Eq.trans ?_ (sum_fst (κ := κ2 (σ := σ) N γ P) (fun p => w.often (a2 (σ := σ) hN γ P hP) p) ⟨(), true⟩)
  refine Finset.sum_equiv (β2 σ N γ P hP) (fun j => ?_) fun j _ => one j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => Sigma.ext rfl (heq_of_eq h), fun h => eq_of_heq (Sigma.mk.inj h).2⟩

/-- **Three outcomes.** Blocks of `a`, `b` and `c` strips are separated in three orders. All three experiments leave the same, and so the share of `a + b` strips is that of `a` and that of `b` together. A block may be empty -/
theorem F_three (hσ : ∀ n, Joined (σ n)) (hM : 3 ≤ M) {N : ℕ} (hN : 0 < N) (a b c : ℕ) (h : a + b + c = N) : w.F hN (a + b) = w.F hN a + w.F hN b ∧ w.F hN a + w.F hN b + w.F hN c = 1 := by
  obtain ⟨γ, hγ⟩ := blocks (![a, b, c]) N (by rw [Fin.sum_univ_three]; exact h)
  have h0 : ∀ i : Fin 3, ∀ t, ∃ j : Fin 3, decide (j = i) = t := by decide
  have h2 : ∀ t, ∃ j : Fin 3, decide (j ≠ 2) = t := by decide
  let x : Fin 3 → ℝ := fun j => w.often (a2 (σ := σ) hN γ (fun j => decide (j = 0)) (h0 0)) (β2 σ N γ _ (h0 0) j)
  have key := fun P hP => w.together hσ hM (a2 (σ := σ) hN γ (fun j => decide (j = 0)) (h0 0)) (β2 σ N γ _ (h0 0)) (by simpa using hM) hN γ 1 le_rfl (fun j => by rw [T2_self]; simp) P hP
  have each : ∀ i, x i = w.F hN (![a, b, c] i) := fun i => by
    have := key (fun j => decide (j = i)) (h0 i)
    simp only [decide_eq_true_eq, Finset.filter_eq', Finset.mem_univ, if_true, Finset.sum_singleton, hγ] at this
    exact this
  have two : x 0 + x 1 = w.F hN (a + b) := by
    have := key (fun j => decide (j ≠ 2)) h2
    simp only [hγ] at this
    rw [show (Finset.univ.filter fun j : Fin 3 => decide (j ≠ 2) = true) = {0, 1} by decide, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at this
    exact this
  have all : x 0 + x 1 + x 2 = 1 := by
    rw [← w.often_one (a2 (σ := σ) hN γ (fun j => decide (j = 0)) (h0 0)), ← Equiv.sum_comp (β2 σ N γ _ (h0 0)), Fin.sum_univ_three]
  have e0 := each 0; have e1 := each 1; have e2 := each 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
  rw [e0, e1] at two; rw [e0, e1, e2] at all
  exact ⟨two.symm, all⟩

/-- hence it is proportional to the number of strips -/
theorem F_share (hσ : ∀ n, Joined (σ n)) (hM : 3 ≤ M) {N : ℕ} (hN : 0 < N) (k : ℕ) (hk : k ≤ N) : w.F hN k = k / N := by
  have zero : w.F hN 0 = 0 := by have := (w.F_three hσ hM hN 0 0 N (by omega)).1; simpa using this
  have full : w.F hN N = 1 := by have := (w.F_three hσ hM hN 0 0 N (by omega)).2; rwa [zero, zero_add, zero_add] at this
  have times : ∀ k ≤ N, w.F hN k = k * w.F hN 1 := fun k => by
    induction k with
    | zero => intro _; rw [zero]; simp
    | succ k ih => intro h; rw [(w.F_three hσ hM hN k 1 (N - (k + 1)) (by omega)).1, ih (by omega)]; push_cast; ring
  have unit := times N le_rfl
  rw [full] at unit
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [times k hk, eq_div_iff N0]
  linear_combination -(k : ℝ) * unit

/-- **The share of every outcome is its weight,** in every experiment with at most `M` outcomes -/
theorem every_few (hσ : ∀ n, Joined (σ n)) (hM : 3 ≤ M) {T : Trial n} (a : Asked σ T) (few : Fintype.card T.ι ≤ M) (i : T.ι) : w.often a i = shareOf T i := by
  classical
  have nn : ∀ i, 0 ≤ self (T.left i) := fun i => by exact_mod_cast self0 (T.left i)
  have cast : ∀ i, ((self (T.left i)).toNat : ℝ) = self (T.left i) := fun i => by exact_mod_cast Int.toNat_of_nonneg (nn i)
  have live := always_live σ a
  by_cases other : ∃ j, j ≠ i
  · obtain ⟨j, hj⟩ := other
    let N := ∑ i, (self (T.left i)).toNat
    have sum : (N : ℝ) = ∑ i, (self (T.left i) : ℝ) := by simp only [N]; push_cast; exact Finset.sum_congr rfl fun i _ => cast i
    have hN : 0 < N := by rw [← sum] at live; exact_mod_cast live
    obtain ⟨γ, hγ⟩ := blocks (fun i => (self (T.left i)).toNat) N rfl
    have := w.together hσ hM a (Equiv.refl _) few hN γ 8 (by norm_num) (fun j => by rw [hγ, cast]; norm_num) (fun j => decide (j = i)) fun b => by
      cases b
      · exact ⟨j, by simpa using hj⟩
      · exact ⟨i, by simp⟩
    simp only [Finset.sum_filter, decide_eq_true_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, hγ, Equiv.refl_apply] at this
    rw [this, w.F_share hσ hM hN _ (Finset.single_le_sum (f := fun i => (self (T.left i)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)), cast, sum]; rfl
  · push Not at other
    have only : ∀ f : T.ι → ℝ, ∑ j, f j = f i := fun f => Finset.sum_eq_single i (fun j _ hj => absurd (other j) hj) (by simp)
    have one := w.often_one a
    rw [only] at one
    rw [only fun j => (self (T.left j) : ℝ)] at live
    rw [one, shareOf, only fun j => (self (T.left j) : ℝ), div_self live.ne']

end Few
end along

/-! ## 6. The theorem -/

section theorems
variable {σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)}

/-- the shares along a way of reading the long run that settles everything -/
noncomputable def along {M : ℕ} (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) (h : EquallyOftenUpTo σ M comes) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : @Few m ⟨U, inferInstance, hU⟩ σ M :=
  letI : LongRun.Along := ⟨U, inferInstance, hU⟩
  { comes := comes
    settled := fun a i => by
      have h : (U.map (LongRun.soFar (comes a) i) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 1) := by
        rw [le_principal_iff]; exact Filter.univ_mem' (f := (U : Filter ℕ)) fun M => LongRun.soFar_mem _ _ M
      obtain ⟨q, -, hq⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
      exact ⟨q, hq⟩
    fact := fun β t t' f f' al i q hq => by
      have d := (h β t t' f f' al i).mono_left hU
      have := Filter.Tendsto.sub hq d
      simp only [sub_zero] at this
      exact this.congr fun M => sub_sub_cancel _ _ }

/-- **Three outcomes are enough.** Let `M ≥ 3`, and let outcomes with which the same is left occur equally often in all experiments with at most `M` outcomes. Then in each of these experiments the relative frequency of every outcome converges to its weight -/
theorem born_up_to (hσ : ∀ n, Joined (σ n)) {M : ℕ} (hM : 3 ≤ M) (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) (h : EquallyOftenUpTo σ M comes) : BornUpTo σ M comes := by
  intro n T a few i
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  let _ : LongRun.Along := ⟨U, inferInstance, hU⟩
  have := (along comes h U hU).often_is a i
  rw [(along comes h U hU).every_few hσ hM a few i] at this
  exact this

/-- An experiment has at most as many outcomes as its continuations. A bound for the longer one is therefore a bound for both -/
theorem not_more {T' T : Trial n} {a' : Asked σ T'} {a : Asked σ T} {π : T'.ι → T.ι} (h : Through σ a' a π) : Fintype.card T.ι ≤ Fintype.card T'.ι := by
  have n0 : 0 < n := by
    by_contra q
    obtain rfl : n = 0 := by omega
    have := always_live σ a; simp only [self_sum] at this; simp at this
  refine Fintype.card_le_of_surjective π ?_
  induction h with
  | here a => exact fun i => ⟨i, rfl⟩
  | @on T' T a' a π h κ inst γ S c hc hS ih => exact fun i => by obtain ⟨j, rfl⟩ := ih i; exact ⟨⟨j, γ j ⟨0, n0⟩⟩, rfl⟩

/-- **The converse,** at every `M` -/
theorem and_back_up_to {M : ℕ} (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) (h : BornUpTo σ M comes) : EquallyOftenUpTo σ M comes := by
  classical
  intro n n' T' T U' U a' a b' b π π' β t t' f f' al i
  have e := (rates_under (h a' f) π i).sub (rates_under (h b' f') π' (β i))
  rw [share_through σ t i, share_through σ t' (β i), share_alike β al i, sub_self] at e
  refine e.congr fun M => ?_
  unfold LongRun.soFar; congr!

/-- **At each `M ≥ 3` the two are equivalent** -/
theorem just_when_up_to (hσ : ∀ n, Joined (σ n)) {M : ℕ} (hM : 3 ≤ M) (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) : EquallyOftenUpTo σ M comes ↔ BornUpTo σ M comes :=
  ⟨born_up_to hσ hM comes, and_back_up_to comes⟩

/-- required of all experiments, the symmetry holds for those with at most `M` outcomes -/
theorem of_all {M : ℕ} (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) (h : OneSymmetry.EquallyOften σ comes) : EquallyOftenUpTo σ M comes :=
  fun β t t' _ _ al i => h β t t' al i

/-- and required for every `M`, it is the symmetry of all experiments -/
theorem for_every_number (comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι) : (∀ M, EquallyOftenUpTo σ M comes) ↔ OneSymmetry.EquallyOften σ comes :=
  ⟨fun h _ _ T' _ U' _ _ _ _ _ _ _ β t t' al i => h (Fintype.card T'.ι + Fintype.card U'.ι) β t t' (Nat.le_add_right _ _) (Nat.le_add_left _ _) al i, fun h _ => of_all comes h⟩

/-! ## 7. What it does not say -/

theorem shares_one {T : Trial n} (a : Asked σ T) : ∑ i, shareOf T i = 1 := by
  unfold shareOf; rw [← Finset.sum_div, div_self (always_live σ a).ne']

/-- an outcome that always occurs has the frequency one -/
theorem always {ι : Type} (i : ι) : RateOf (fun _ => i) i 1 := by
  classical
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  rw [Finset.filter_true_of_mem fun _ _ => rfl, Finset.card_range, div_self (by positivity)]

/-- **Nothing follows for experiments with more outcomes.** The symmetry can hold for all experiments with at most `M` outcomes while Born's rule fails for one with `M + 1` -/
theorem nothing_of_more {M : ℕ} (hM : 1 ≤ M) : ∃ comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι, EquallyOftenUpTo σ M comes ∧ ¬ BornUpTo σ (M + 1) comes := by
  classical
  obtain ⟨fair, h⟩ := OneSymmetry.it_can_be_had (σ := σ)
  have some : ∀ {n : ℕ} {T : Trial n}, Asked σ T → Nonempty T.ι := fun {n T} a => by
    by_contra h; rw [not_nonempty_iff] at h; have := always_live σ a; simp at this
  refine ⟨fun {_ T} a j => if Fintype.card T.ι ≤ M then fair a j else (some a).some, fun β t t' f f' al i => ?_, fun b => ?_⟩
  · simp only [if_pos f, if_pos f']; exact h β t t' al i
  -- which of `M + 1` strips with equal amplitudes?
  let T : Trial (M + 1) := Trial.next σ ⟨Unit, inferInstance, fun _ => even (M + 1)⟩ (fun _ => Fin (M + 1)) (fun _ s => s) fun _ => [[]]
  let a : Asked σ T := .next (.start (even (M + 1)) (even_live (Nat.succ_pos M))) (fun _ => Fin (M + 1)) (fun _ s => s) (fun _ => [[]]) 1 le_rfl fun _ => keeps_one σ
  have card : Fintype.card T.ι = M + 1 := (Fintype.card_congr (⟨fun p => p.2, fun b => ⟨(), b⟩, fun _ => rfl, fun _ => rfl⟩ : (Σ _ : Unit, Fin (M + 1)) ≃ Fin (M + 1))).trans (Fintype.card_fin _)
  have each : ∀ p : T.ι, (self (T.left p) : ℝ) = 16 := fun p => by
    have num : ∀ s, zs (T.left p) s = if s = p.2 then 2 * zs (even (M + 1)) s else 0 := fun s => by
      show zs (group (fun s => s) p.2 (done (σ _) [[]] (even (M + 1)))) s = _; rw [group_num, done_one]
    rw [self_block _ (fun s => s = p.2) 32 fun s => by rw [num]; split_ifs; exacts [by rw [normSq_mul, even_num]; norm_num, map_zero _]]
    rw [Finset.filter_eq' Finset.univ p.2, if_pos (Finset.mem_univ _), Finset.card_singleton]; norm_num
  have r := b a card.le (some a).some
  have e : (fun j => if Fintype.card T.ι ≤ M then fair a j else (some a).some) = fun _ => (some a).some := funext fun j => if_neg (by omega)
  simp only [e] at r
  have q := rate_one_value (always _) r
  rw [shareOf, Finset.sum_congr rfl fun p _ => each p, each, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, eq_div_iff (by positivity)] at q
  have : (1 : ℝ) ≤ M := by exact_mod_cast hM
  push_cast at q; linarith

/-- of at most two numbers that are not zero, the squares go together with the sums: either no two of them are added, or nothing else is there -/
theorem two_pieces {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (f : β → ℝ) (two : ∀ p q r, f p ≠ 0 → f q ≠ 0 → f r ≠ 0 → p = q ∨ p = r ∨ q = r) (π : β → α) (i : α) :
    (∑ p with π p = i, f p ^ 2) * ∑ j, (∑ p with π p = j, f p) ^ 2 = (∑ p with π p = i, f p) ^ 2 * ∑ p, f p ^ 2 := by
  classical
  by_cases h : ∃ p q, f p ≠ 0 ∧ f q ≠ 0 ∧ π p = π q ∧ p ≠ q
  · obtain ⟨p, q, hp, hq, e, ne⟩ := h
    have off : ∀ r, π r ≠ π p → f r = 0 := fun r hr => by
      by_contra n
      rcases two p q r hp hq n with h | h | h
      · exact ne h
      · exact hr (by rw [h])
      · exact hr (by rw [← h, e])
    have all : ∀ g : β → ℝ, (∀ r, f r = 0 → g r = 0) → ∀ j, ∑ r with π r = j, g r = if j = π p then ∑ r, g r else 0 := fun g hg j => by
      split_ifs with hj
      · subst hj
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => hg r (off r ?_)
        simpa using hr
      · refine Finset.sum_eq_zero fun r hr => hg r (off r ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; rw [hr]; exact hj
    have a1 := all f fun _ h => h
    have a2 := all (fun r => f r ^ 2) fun r h => by simp [h]
    have b : ∑ j, (∑ r with π r = j, f r) ^ 2 = (∑ r, f r) ^ 2 := by
      simp only [a1]
      rw [Finset.sum_eq_single (π p) (fun j _ hj => by rw [if_neg hj]; simp) (by simp), if_pos rfl]
    rw [b, a1 i, show ∑ r with π r = i, f r ^ 2 = _ from a2 i]; split_ifs <;> ring
  · push Not at h
    have sq : ∀ j, (∑ p with π p = j, f p) ^ 2 = ∑ p with π p = j, f p ^ 2 := fun j => by
      by_cases l : ∃ p, π p = j ∧ f p ≠ 0
      · obtain ⟨p, hp, h0⟩ := l
        have z : ∀ r ∈ Finset.univ.filter (fun r => π r = j), r ≠ p → f r = 0 := fun r hr n => by
          by_contra q
          exact n (h p r h0 q (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; rw [hp, hr])).symm
        have mem : p ∈ Finset.univ.filter fun r => π r = j := by simpa using hp
        rw [Finset.sum_eq_single_of_mem p mem z, Finset.sum_eq_single_of_mem p mem fun r hr n => by rw [z r hr n]; simp]
      · push Not at l
        have z : ∀ r ∈ Finset.univ.filter (fun r => π r = j), f r = 0 := fun r hr => l r (by simpa using hr)
        rw [Finset.sum_eq_zero z, Finset.sum_eq_zero fun r hr => by rw [z r hr]; simp]; simp
    rw [sq i, Finset.sum_congr rfl fun j _ => sq j, Finset.sum_fiberwise]

theorem squares_live {T : Trial n} (a : Asked σ T) : 0 < ∑ j, shareOf T j ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) fun h => ?_
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 h.symm
  have := shares_one a
  rw [Finset.sum_eq_zero fun j hj => by simpa using z j hj] at this; exact zero_ne_one this

/-- there is a series of outcomes whose frequencies go by the squares of the weights -/
theorem by_squares {T : Trial n} (a : Asked σ T) : ∃ x : ℕ → T.ι, ∀ i, RateOf x i (shareOf T i ^ 2 / ∑ j, shareOf T j ^ 2) := by
  have live := always_live σ a
  have cast : ∀ i, ((self (T.left i)).toNat : ℝ) = self (T.left i) := fun i => by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ self (T.left i) by exact_mod_cast self0 (T.left i))
  have e : ∀ i, shareOf T i ^ 2 = ((self (T.left i)).toNat ^ 2 : ℕ) / (∑ j, (self (T.left j) : ℝ)) ^ 2 := fun i => by rw [shareOf, div_pow]; push_cast; rw [cast]
  have tot : (∑ j, shareOf T j ^ 2) = ((∑ j, (self (T.left j)).toNat ^ 2 : ℕ) : ℝ) / (∑ j, (self (T.left j) : ℝ)) ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_div, Nat.cast_sum]
  have p : 0 < ∑ i, (self (T.left i)).toNat ^ 2 := by
    have := squares_live a; rw [tot] at this
    by_contra q
    rw [show ∑ i, (self (T.left i)).toNat ^ 2 = 0 by omega] at this; simp at this
  obtain ⟨x, -, hx⟩ := a_series (fun i => (self (T.left i)).toNat ^ 2) p
  refine ⟨x, fun i => ?_⟩
  rw [e, tot, div_div_div_cancel_right₀ (pow_ne_zero 2 live.ne')]; exact hx i

/-- **Two outcomes are not enough.** There is a series of outcomes for every experiment with the symmetry for all experiments with at most two outcomes, in which Born's rule fails for one of them. Its frequencies go by the squares of the weights: an outcome with the weight 1/3 occurs one time in five -/
theorem two_are_not_enough : ∃ comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι, EquallyOftenUpTo σ 2 comes ∧ ¬ BornUpTo σ 2 comes := by
  classical
  let r : ∀ {n : ℕ} (T : Trial n), T.ι → ℝ := fun T i => shareOf T i ^ 2 / ∑ j, shareOf T j ^ 2
  have pos : ∀ {n : ℕ} {T : Trial n}, Asked σ T → 0 < ∑ j, shareOf T j ^ 2 := fun a => squares_live a
  have series : ∀ {n : ℕ} {T : Trial n} (a : Asked σ T), ∃ x : ℕ → T.ι, ∀ i, RateOf x i (r T i) := fun a => by_squares a
  refine ⟨fun a => (series a).choose, fun {n n' T' T U' U a' a b' b π π'} β t t' f f' al i => ?_, fun b => ?_⟩
  · -- the frequencies of the longer experiment add up to those of the shorter
    have under : ∀ {n : ℕ} {T' T : Trial n} {a' : Asked σ T'} {a : Asked σ T} {π : T'.ι → T.ι}, Through σ a' a π → Fintype.card T'.ι ≤ 2 → ∀ i, ∑ p with π p = i, r T' p = r T i := fun {n T' T a' a π} t f i => by
      have := two_pieces (fun p => shareOf T' p) (fun p q s _ _ _ => by
        by_contra h; push Not at h
        have : Finset.card {p, q, s} = 3 := Finset.card_eq_three.2 ⟨p, q, s, h.1, h.2.1, h.2.2, rfl⟩
        have := Finset.card_le_univ ({p, q, s} : Finset T'.ι); omega) π i
      simp only [share_through σ t] at this
      show ∑ p with π p = i, shareOf T' p ^ 2 / _ = _
      rw [← Finset.sum_div, div_eq_div_iff (pos a').ne' (pos a).ne', this]
    have e := (rates_under (series a').choose_spec π i).sub (rates_under (series b').choose_spec π' (β i))
    have same : r U (β i) = r T i := by
      show shareOf U (β i) ^ 2 / ∑ j, shareOf U j ^ 2 = _
      rw [← Equiv.sum_comp β, share_alike β al]; simp only [share_alike β al]; rfl
    rw [under t f i, under t' f' (β i), same, sub_self] at e
    refine e.congr fun M => ?_
    unfold LongRun.soFar; congr!
  · -- one strip of three
    have q := rate_one_value ((series (a1 (σ := σ) (N := 3) (by norm_num) fun s => decide (s = 0))).choose_spec ⟨(), true⟩) (b (a1 (σ := σ) (N := 3) (by norm_num) fun s => decide (s = 0)) (T1_card _).le ⟨(), true⟩)
    have sum : ∀ f : (Σ _ : Unit, Bool) → ℝ, ∑ p, f p = f ⟨(), true⟩ + f ⟨(), false⟩ := fun f => by rw [Fintype.sum_sigma]; simp
    have w1 : shareOf (T1 σ 3 fun s => decide (s = 0)) ⟨(), true⟩ = 1 / 3 := (T1_share (σ := σ) (fun s : Fin 3 => decide (s = 0)) ⟨(), true⟩).trans (by
      show ((Finset.univ.filter fun s : Fin 3 => decide (s = 0) = true).card : ℝ) / (3 : ℕ) = _
      rw [show (Finset.univ.filter fun s : Fin 3 => decide (s = 0) = true).card = 1 by decide]; norm_num)
    have w2 : shareOf (T1 σ 3 fun s => decide (s = 0)) ⟨(), false⟩ = 2 / 3 := (T1_share (σ := σ) (fun s : Fin 3 => decide (s = 0)) ⟨(), false⟩).trans (by
      show ((Finset.univ.filter fun s : Fin 3 => decide (s = 0) = false).card : ℝ) / (3 : ℕ) = _
      rw [show (Finset.univ.filter fun s : Fin 3 => decide (s = 0) = false).card = 2 by decide]; norm_num)
    have : r (T1 σ 3 fun s => decide (s = 0)) ⟨(), true⟩ = 1 / 5 := by
      have t := sum fun p => shareOf (T1 σ 3 fun s => decide (s = 0)) p ^ 2
      refine (congrArg₂ (fun x y : ℝ => x ^ 2 / y) w1 (t.trans (congrArg₂ (fun x y : ℝ => x ^ 2 + y ^ 2) w1 w2))).trans ?_
      norm_num
    rw [this, w1] at q; norm_num at q

end theorems
end Minimal.ThreeOutcomes
