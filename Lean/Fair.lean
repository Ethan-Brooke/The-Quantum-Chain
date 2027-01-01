/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PaperMore
import MeterTrials
import AllTheOrders

/-!
**How often, from counting how it can stand.**
In a machine that is settled at every step, each answer is settled by how everything stood before. For one experiment that can be so in finitely many ways.
1. Call the settling *fair* when fellow answers, with which the same is left, are settled by equal parts of the ways. Then each answer is settled by just its share of them. Nothing is said of chance, of how often, or of a limit.
2. There is a fair one: the first of the places to try, in some order.
3. If each of the ways comes as often as any other, each answer comes as often as its share.
4. Of all the strings of ways, all but a small part are near that, and the plain count of strings is the only count that no exchange changes.
5. It can't be had of every string. Every string of answers comes of some string of orders.
-/
set_option autoImplicit false
open Matrix Complex Filter Topology
open scoped ComplexOrder

namespace Minimal
open Simple (Bits turn Step step steps score self done zs z val Ms Joined share ρ A)
variable {n n' : ℕ} {m : ℕ → ℕ} {σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)}

open Classical in
/-- the part of the ways in which `f` comes to `i` -/
noncomputable def part {Λ ι : Type} [Fintype Λ] (f : Λ → ι) (i : ι) : ℝ := ((Finset.univ.filter fun l => f l = i).card : ℝ) / Fintype.card Λ

theorem part_under {Λ ι ι' : Type} [Fintype Λ] [Fintype ι] [DecidableEq ι'] (f : Λ → ι) (π : ι → ι') (i : ι') : part (fun l => π (f l)) i = ∑ k with π k = i, part f k := by
  classical
  simp only [part, ← Finset.sum_div, ← Nat.cast_sum]; congr 2
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter fun k => π k = i) (fun l hl => by simpa using hl)]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1; ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hk, h⟩⟩

variable (σ) in
/-- **Settled fairly.** For each experiment, finitely many ways that it can stand beforehand, and the answer that each way settles. Where nothing tells two experiments apart, answer by answer, as far as they have been recorded, fellow answers have equal parts of the ways -/
structure Fair where
  Λ : ∀ {n : ℕ} {T : Trial n}, Asked σ T → Type
  fin : ∀ {n : ℕ} {T : Trial n} (a : Asked σ T), Fintype (Λ a)
  ne : ∀ {n : ℕ} {T : Trial n} (a : Asked σ T), Nonempty (Λ a)
  out : ∀ {n : ℕ} {T : Trial n} (a : Asked σ T), Λ a → T.ι
  fair : ∀ {n n' : ℕ} {T' T : Trial n} {U' U : Trial n'} {a' : Asked σ T'} {a : Asked σ T} {b' : Asked σ U'} {b : Asked σ U} {π : T'.ι → T.ι} {π' : U'.ι → U.ι} (β : T.ι ≃ U.ι),
    Through σ a' a π → Through σ b' b π' → Alike T U β → ∀ i, @part _ _ (fin a') (fun l => π (out a' l)) i = @part _ _ (fin b') (fun l => π' (out b' l)) (β i)
attribute [instance] Fair.fin Fair.ne

/-! ## 1. Each answer has its share of the ways -/

theorem round_and_round (p : ℕ → Prop) [DecidablePred p] (K : ℕ) (hK : 0 < K) (per : Function.Periodic p K) :
    Tendsto (fun M => (((Finset.range M).filter p).card : ℝ) / M) atTop (𝓝 ((((Finset.range K).filter p).card : ℝ) / K)) := by
  set C := fun M => ((Finset.range M).filter p).card with hC
  have add : ∀ M, C (M + K) = C M + C K := fun M => by
    have h1 : C (M + K) = C M + ((Finset.Ico M (M + K)).filter p).card := by
      simp only [hC, Finset.range_eq_Ico]
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 M (M + K))), ← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)]
    rw [h1, Nat.filter_Ico_card_eq_of_periodic M K p per, Nat.count_eq_card_filter_range]
  have mul : ∀ q r, C (q * K + r) = q * C K + C r := fun q r => by
    induction q with
    | zero => simp
    | succ q ih => rw [show (q + 1) * K + r = (q * K + r) + K by ring, add, ih]; ring
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have bound : ∀ M : ℕ, 0 < M → |(C M : ℝ) / M - C K / K| ≤ K / M := fun M hM => by
    have M0 : (0 : ℝ) < M := by exact_mod_cast hM
    have dm := Nat.div_add_mod M K
    have r := Nat.mod_lt M hK
    have cr : C (M % K) ≤ M % K := (Finset.card_filter_le _ _).trans (by simp)
    have ck : C K ≤ K := (Finset.card_filter_le _ _).trans (by simp)
    have e : (C M : ℝ) = (M / K : ℕ) * C K + C (M % K) := by
      have := mul (M / K) (M % K); rw [show M / K * K + M % K = M by rw [mul_comm]; exact dm] at this; rw [this]; push_cast; ring
    have dm' : (M : ℝ) = K * (M / K : ℕ) + (M % K : ℕ) := by exact_mod_cast dm.symm
    have key : (C M : ℝ) / M - C K / K = (C (M % K) * K - (M % K : ℕ) * C K) / (M * K) := by
      rw [div_sub_div _ _ M0.ne' K0.ne', e]; congr 1; rw [dm']; push_cast; ring
    rw [key, abs_div, abs_of_pos (mul_pos M0 K0), div_le_div_iff₀ (mul_pos M0 K0) M0]
    have r' : ((M % K : ℕ) : ℝ) ≤ K := by exact_mod_cast r.le
    have cr' : (C (M % K) : ℝ) ≤ K := by exact_mod_cast cr.trans r.le
    have ck' : (C K : ℝ) ≤ K := by exact_mod_cast ck
    have a1 : |(C (M % K) : ℝ) * K - (M % K : ℕ) * C K| ≤ K * K := by
      rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (C (M % K)), Nat.cast_nonneg (α := ℝ) (C K), Nat.cast_nonneg (α := ℝ) (M % K)]
    calc _ ≤ (K * K : ℝ) * M := mul_le_mul_of_nonneg_right a1 M0.le
      _ = _ := by ring
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (g := fun M : ℕ => (K : ℝ) / M) ((eventually_gt_atTop 0).mono fun M hM => by rw [Real.dist_eq]; exact bound M hM) (tendsto_const_div_atTop_nhds_zero_nat _)

/-- the ways, one after another, over and over -/
noncomputable def overAndOver (Λ : Type) [Fintype Λ] [Nonempty Λ] (j : ℕ) : Λ := (Fintype.equivFin Λ).symm ⟨j % Fintype.card Λ, Nat.mod_lt _ Fintype.card_pos⟩

theorem over_and_over {Λ ι : Type} [Fintype Λ] [Nonempty Λ] (f : Λ → ι) (i : ι) : Tendsto (LongRun.soFar (fun j => f (overAndOver Λ j)) i) atTop (𝓝 (part f i)) := by
  classical
  have := round_and_round (fun j => f (overAndOver Λ j) = i) (Fintype.card Λ) Fintype.card_pos fun j => by simp [overAndOver]
  have e : ((Finset.range (Fintype.card Λ)).filter fun j => f (overAndOver Λ j) = i).card = (Finset.univ.filter fun l => f l = i).card := by
    refine Finset.card_bij (fun j _ => overAndOver Λ j) (fun j hj => by simpa using (Finset.mem_filter.1 hj).2) (fun j hj k hk h => ?_) fun l hl => ?_
    · have a := Finset.mem_range.1 (Finset.mem_filter.1 hj).1; have b := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
      have := congrArg Fin.val ((Fintype.equivFin Λ).symm.injective h)
      simpa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] using this
    · have q : overAndOver Λ (Fintype.equivFin Λ l) = l := by simp [overAndOver, Nat.mod_eq_of_lt (Fintype.equivFin Λ l).2]
      exact ⟨Fintype.equivFin Λ l, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨(Fintype.equivFin Λ l).2, by rw [q]; simpa using hl⟩, q⟩
  have q : (𝓝 ((((Finset.range (Fintype.card Λ)).filter fun j => f (overAndOver Λ j) = i).card : ℝ) / Fintype.card Λ)) = 𝓝 (part f i) := by rw [e, part]
  rw [q] at this
  refine this.congr fun M => ?_
  unfold LongRun.soFar; congr!

/-- let the ways come over and over -/
noncomputable def Fair.goesRound (w : Fair σ) : LongRun.OneClause σ where
  comes a j := w.out a (overAndOver (w.Λ a) j)
  asOften := fun {_ _ T' T U' U a' a b' b π π'} β h h' al i => by
    have e := (over_and_over (fun l => π (w.out a' l)) i).sub (over_and_over (fun l => π' (w.out b' l)) (β i))
    rw [w.fair β h h' al i, sub_self] at e; exact e

/-- **Each answer is settled by just its share of the ways.** A count, with no word of chance or of how often -/
theorem Fair.its_share (w : Fair σ) (hσ : ∀ n, Joined (σ n)) {T : Trial n} (a : Asked σ T) (i : T.ι) : part (w.out a) i = shareOf T i :=
  tendsto_nhds_unique (over_and_over (w.out a) i) (LongRun.every_rate w.goesRound hσ a i)

/-! ## 2. There is a fair one -/

/-- **The first to try, in some order, is fair** -/
theorem there_is_a_fair_one : ∃ w : Fair σ, ∀ {n : ℕ} {T : Trial n} (a : Asked σ T), ∃ (o : Order T) (e : w.Λ a ≃ Equiv.Perm (Fin (Fintype.card T.Place))), ∀ l, w.out a l = firstOf σ a ((e l).trans o) := by
  classical
  have share : ∀ {n : ℕ} {T : Trial n} (a : Asked σ T) (i : T.ι), part (fun s : Equiv.Perm (Fin (Fintype.card T.Place)) => firstOf σ a (s.trans (Fintype.equivFin T.Place).symm)) i = shareOf T i := fun a i => by
    rw [← out_of_all_the_orders σ a (Fintype.equivFin _).symm i, part]
  have stage : ∀ {n : ℕ} {T' T : Trial n} {a' : Asked σ T'} {a : Asked σ T} {π : T'.ι → T.ι} (h : Through σ a' a π) (i : T.ι), part (fun s : Equiv.Perm (Fin (Fintype.card T'.Place)) => π (firstOf σ a' (s.trans (Fintype.equivFin T'.Place).symm))) i = shareOf T i := fun {_ T' T a' a π} h i => by
    rw [part_under (fun s : Equiv.Perm (Fin (Fintype.card T'.Place)) => firstOf σ a' (s.trans (Fintype.equivFin T'.Place).symm)) π i, ← share_through σ h i]
    exact Finset.sum_congr rfl fun k _ => share a' k
  refine ⟨Fair.mk (σ := σ) (fun {n T} _ => Equiv.Perm (Fin (Fintype.card T.Place))) (fun _ => inferInstance) (fun _ => ⟨1⟩) (fun {n T} a s => firstOf σ a (s.trans (Fintype.equivFin T.Place).symm))
      (fun {n n' T' T U' U a' a b' b π π'} β h h' al i => by rw [stage h i, stage h' (β i), share_alike β al i]), fun a => ⟨(Fintype.equivFin _).symm, Equiv.refl _, fun _ => rfl⟩⟩

/-! ## 3. How often -/

/-- **If every way comes as often as any other, each answer comes as often as its share** -/
theorem Fair.as_often_as_its_share (w : Fair σ) (hσ : ∀ n, Joined (σ n)) {T : Trial n} (a : Asked σ T) (s : ℕ → w.Λ a) (even : ∀ l, RateOf s l (1 / Fintype.card (w.Λ a))) (i : T.ι) : RateOf (fun j => w.out a (s j)) i (shareOf T i) := by
  classical
  have := rates_under even (w.out a) i
  rw [← w.its_share hσ a i, part]
  convert this using 1
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-! ## 4. Nearly all, and by the only count there is -/

open Classical in
/-- **Of all the strings of `N` ways, the part in which answer `i` came at a rate off its share by `δ` or more is at most one in `4 N δ²`** -/
theorem Fair.nearly_all (w : Fair σ) (hσ : ∀ n, Joined (σ n)) {T : Trial n} (a : Asked σ T) (i : T.ι) (N : ℕ) (hN : 1 ≤ N) (δ : ℝ) (hδ : 0 < δ) :
    ((Finset.univ.filter fun s : Fin N → w.Λ a => δ ≤ |((Finset.univ.filter fun j => w.out a (s j) = i).card : ℝ) / N - shareOf T i|).card : ℝ) / Fintype.card (Fin N → w.Λ a) ≤ 1 / (4 * N * δ ^ 2) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine (few_are_far (fun l => w.out a l = i) N hN δ hδ _ (by rw [← w.its_share hσ a i, part])).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (2 * shareOf T i - 1), mul_pos N0 (pow_pos hδ 2)]

/-- **The only count.** Let moves take any way to any other. A measure of the strings of ways that no move, made in one trial, changes is the plain count. So the trials are apart from one another, and that is not put in -/
theorem the_only_count {Λ G : Type} [Fintype Λ] [Group G] [MulAction G Λ] [MulAction.IsPretransitive G Λ] {N : ℕ} (μ : (Fin N → Λ) → ℝ) (one : ∑ s, μ s = 1) (still : ∀ j (g : G) s, μ (Function.update s j (g • s j)) = μ s) :
    ∀ s, μ s = 1 / Fintype.card (Fin N → Λ) := by
  classical
  have same : ∀ s t, μ s = μ t := fun s t => by
    have : ∀ J : Finset (Fin N), μ (fun j => if j ∈ J then t j else s j) = μ s := fun J => by
      induction J using Finset.induction_on with
      | empty => simp
      | insert j J hj ih =>
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (s j) (t j)
        rw [← ih, ← still j g (fun q => if q ∈ J then t q else s q)]; congr 1; funext k
        by_cases e : k = j
        · subst e; simp only [Finset.mem_insert_self, if_true, Function.update_self, if_neg hj]; first | exact hg | exact hg.symm | (rw [hg])
        · simp [Function.update_of_ne e, e]
    have := this Finset.univ; simpa using this.symm
  intro s
  have : ∑ t, μ t = Fintype.card (Fin N → Λ) * μ s := by rw [Finset.sum_congr rfl fun t _ => same t s, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [one] at this
  haveI : Nonempty (Fin N → Λ) := ⟨s⟩
  have c : (Fintype.card (Fin N → Λ) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp; linarith

/-- the orders are taken any to any other by exchanges -/
theorem orders_any_to_any (K : ℕ) : MulAction.IsPretransitive (Equiv.Perm (Fin K)) (Equiv.Perm (Fin K)) := inferInstance

/-! ## 5. Not of every string -/

/-- **Every string of answers comes of some string of orders,** if each of them can come at all. So no rule for how often can be had of every string -/
theorem any_string_can_come {T : Trial n} (a : Asked σ T) (s : ℕ → T.ι) (can : ∀ j, self (T.left (s j)) ≠ 0) : ∃ o : ℕ → Order T, ∀ j, firstOf σ a (o j) = s j := by
  classical
  have : ∀ i : T.ι, self (T.left i) ≠ 0 → ∃ o : Order T, firstOf σ a o = i := fun i hi => by
    by_contra q; push Not at q
    have z := out_of_all_the_orders σ a (Fintype.equivFin T.Place).symm i
    rw [Finset.filter_eq_empty_iff.2 fun π _ => q _, Finset.card_empty, Nat.cast_zero, zero_div] at z
    have s0 : (self (T.left i) : ℝ) ≠ 0 := by exact_mod_cast hi
    have tot : 0 < ∑ j, (self (T.left j) : ℝ) := lt_of_lt_of_le (lt_of_le_of_ne (self0 _) s0.symm) (Finset.single_le_sum (f := fun j => (self (T.left j) : ℝ)) (fun j _ => self0 _) (Finset.mem_univ i))
    exact (div_ne_zero s0 tot.ne') z.symm
  exact ⟨fun j => (this _ (can j)).choose, fun j => (this _ (can j)).choose_spec⟩

end Minimal
#print axioms Minimal.Fair.its_share
#print axioms Minimal.there_is_a_fair_one
#print axioms Minimal.Fair.as_often_as_its_share
#print axioms Minimal.Fair.nearly_all
#print axioms Minimal.the_only_count
#print axioms Minimal.any_string_can_come
