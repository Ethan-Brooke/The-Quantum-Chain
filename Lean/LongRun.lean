/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import EveryTrial
import Mathlib.Topology.Ultrafilter

/-!
**How often, from one clause.**
Before, it was put in that each answer comes at some rate. That is not needed. One clause does it: in two series, where the same is left with fellow answers, the fellow answers come as often, but for a difference that goes to nought. It is said of what has been recorded so far, whatever is asked later.
From that alone every rate settles, and each answer comes as often as its share.
How it is proved: take any way of reading the long run that settles everything (an ultrafilter). Along it all of `OneFact.lean` and `EveryTrial.lean` go through as they stand, so the rate along it is the share. It is the same whichever was taken, and so the plain limit is there.
Sections 1 to 3 are those two files again, with the limit taken along a filter `Along.l`. Section 4 is new.
-/
set_option autoImplicit false

open Matrix Complex Filter Topology
open scoped ComplexOrder

namespace Minimal.LongRun

open Simple (Bits turn Step step steps score self done zs z val Ms Joined share ρ A)

/-- a way to read the long run -/
class Along where
  l : Filter ℕ
  ne : l.NeBot
  le : l ≤ atTop
attribute [instance] Along.ne

section along
variable [Along]
variable {n n' : ℕ} {m : ℕ → ℕ} (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n))

/-! ## 2. How often, counted -/

open Classical in
/-- `i` comes at the rate `q`: so many of the first `M`, out of `M`, comes to `q` as `M` grows -/
def RateOf {ι : Type} (x : ℕ → ι) (i : ι) (q : ℝ) : Prop := Tendsto (fun M : ℕ => (((Finset.range M).filter fun j => x j = i).card : ℝ) / M) Along.l (𝓝 q)

/-- **A world in which trials are run.** Whatever is asked, trial after trial, one answer comes each time.
`settled`: each answer comes at some rate.
`fact`: the rate is a fact about the trial at that point. It goes by what the trial leaves with each answer. So it is the same for two trials that nothing tells apart, answer by answer, whatever is asked of either later -/
structure World where
  comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι
  settled : ∀ {n : ℕ} {T : Trial n} (a : Asked σ T) (i : T.ι), ∃ q, RateOf (comes a) i q
  fact : ∀ {n n' : ℕ} {T' T : Trial n} {U' U : Trial n'} {a' : Asked σ T'} {a : Asked σ T} {b' : Asked σ U'} {b : Asked σ U} {π : T'.ι → T.ι} {π' : U'.ι → U.ι} (β : T.ι ≃ U.ι),
    Through σ a' a π → Through σ b' b π' → Alike T U β → ∀ i q, RateOf (fun j => π (comes a' j)) i q → RateOf (fun j => π' (comes b' j)) (β i) q

section rates
variable {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem rate_one_value {x : ℕ → ι} {i : ι} {p q : ℝ} (h : RateOf x i p) (h' : RateOf x i q) : p = q := tendsto_nhds_unique h h'

theorem rate_nonneg {x : ℕ → ι} {i : ι} {q : ℝ} (h : RateOf x i q) : 0 ≤ q := ge_of_tendsto h (Eventually.of_forall fun M => by positivity)

/-- **one answer each time, so the rates add to one** -/
theorem rates_one {x : ℕ → ι} {q : ι → ℝ} (h : ∀ i, RateOf x i (q i)) : ∑ i, q i = 1 := by
  classical
  have a := tendsto_finsetSum Finset.univ fun i _ => h i
  refine tendsto_nhds_unique a (tendsto_const_nhds.congr' ?_)
  filter_upwards [Along.le (eventually_gt_atTop 0)] with M hM
  rw [← Finset.sum_div, eq_div_iff (by positivity), one_mul, ← Nat.cast_sum]
  have := Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.range M) (t := Finset.univ) fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  rw [Finset.card_range] at this
  exact_mod_cast (by convert this : M = ∑ i, ((Finset.range M).filter fun j => x j = i).card)

open Classical in
/-- **what comes later is counted under what came first.** The rates of all that `i` went on to be add to the rate of `i` -/
theorem rates_under {x : ℕ → ι} {q : ι → ℝ} (h : ∀ k, RateOf x k (q k)) (π : ι → ι') (i : ι') : RateOf (fun j => π (x j)) i (∑ k with π k = i, q k) := by
  have a := tendsto_finsetSum (Finset.univ.filter fun k => π k = i) fun k _ => h k
  refine a.congr fun M => ?_
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  have := Finset.card_eq_sum_card_fiberwise (f := x) (s := (Finset.range M).filter fun j => π (x j) = i) (t := Finset.univ.filter fun k => π k = i) fun j hj => by
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hj ⊢; exact hj.2
  rw [this]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hk⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
end rates

/-! ## 4. In such a world -/

namespace World
variable {σ} (w : World σ)

/-- how often answer `i` comes -/
noncomputable def often {T : Trial n} (a : Asked σ T) (i : T.ι) : ℝ := (w.settled a i).choose
theorem often_is {T : Trial n} (a : Asked σ T) (i : T.ι) : RateOf (w.comes a) i (w.often a i) := (w.settled a i).choose_spec

theorem often_one {T : Trial n} (a : Asked σ T) : (∀ i, 0 ≤ w.often a i) ∧ ∑ i, w.often a i = 1 := ⟨fun i => rate_nonneg (w.often_is a i), rates_one (w.often_is a)⟩

theorem often_alike {T : Trial n} {U : Trial n'} (a : Asked σ T) (b : Asked σ U) (β : T.ι ≃ U.ι) (h : Alike T U β) (i : T.ι) : w.often a i = w.often b (β i) :=
  rate_one_value (w.fact β (.here a) (.here b) h i _ (w.often_is a i)) (w.often_is b (β i))

theorem same_trial (T : Trial n) : Alike T T (Equiv.refl _) := alike_of_num T T _ id (fun _ _ h => h) 1 1 le_rfl le_rfl (fun _ _ => rfl) fun _ t h => absurd rfl (h t)

/-- **how often the answers to the next question come, taken together under the answer they came after, is how often that answer came.** That what is asked next changes nothing is in `fact`. That the rest adds up is counting -/
theorem often_stays {T : Trial n} (a : Asked σ T) (κ : T.ι → Type) [∀ i, Fintype (κ i)] (γ : ∀ i, Fin n → κ i) (S : T.ι → List (List (Step n (m n)))) (c : ℕ) (hc : 1 ≤ c) (hS : ∀ i, KeepsTheTable σ (S i) c) (i : T.ι) :
    ∑ k, w.often (.next a κ γ S c hc hS) ⟨i, k⟩ = w.often a i := by
  classical
  let a' : Asked σ (T.next σ κ γ S) := .next a κ γ S c hc hS
  have h1 : RateOf (fun j => (w.comes a' j).1) i (w.often a i) := w.fact (Equiv.refl _) (.here a) (.on (.here a) κ γ S c hc hS) (same_trial T) i _ (w.often_is a i)
  have h2 := rates_under (w.often_is a') (fun p => p.1) i
  rw [rate_one_value h1 h2]
  exact (sum_fst (κ := κ) (fun p => w.often a' p) i).symm

/-- two answers that leave the same come as often: they could change names -/
theorem same_left {T : Trial n} (a : Asked σ T) (p q : T.ι) (h : ∀ r, zs (T.left p) r = zs (T.left q) r) : w.often a p = w.often a q := by
  classical
  have := w.often_alike a a (Equiv.swap p q) (alike_of_num T T _ id (fun _ _ h => h) 1 1 le_rfl le_rfl (fun i r => ?_) fun _ t h => absurd rfl (h t)) p
  · rwa [Equiv.swap_apply_left] at this
  · rw [Equiv.swap_apply_def]; split_ifs with h1 h2
    · subst h1; rw [id, h]
    · subst h2; rw [id, h]
    · rfl

open Classical in
/-- **where nothing is left, the rate is nought.** It is a limit. The name says too much: such an answer may still come now and then -/
theorem nothing_comes {T : Trial n} (a : Asked σ T) (i : T.ι) (h0 : ∀ r, zs (T.left i) r = 0) : w.often a i = 0 := by
  -- ask of that answer alone a question with two answers, both empty
  let κ : T.ι → Type := fun j => {b : Bool // b = true → j = i}
  let γ : ∀ j, Fin n → κ j := fun j _ => ⟨false, by simp⟩
  let a1 : Asked σ (T.next σ κ γ fun _ => [[]]) := .next a κ γ (fun _ => [[]]) 1 le_rfl fun _ => keeps_one σ
  have z1 : ∀ (k : κ i) r, zs ((T.next σ κ γ fun _ => [[]]).left ⟨i, k⟩) r = 0 := fun k r => by
    show zs (group (γ i) k (done (σ n) [[]] (T.left i))) r = 0
    rw [group_num, done_one, h0]; simp
  let p0 : (T.next σ κ γ fun _ => [[]]).ι := ⟨i, ⟨true, fun _ => rfl⟩⟩
  let p1 : (T.next σ κ γ fun _ => [[]]).ι := ⟨i, ⟨false, by simp⟩⟩
  have ne : p1 ≠ p0 := fun e => by
    have := eq_of_heq (Sigma.mk.inj e).2
    simpa using congrArg Subtype.val this
  -- and again, of one of the two
  let κ' : (T.next σ κ γ fun _ => [[]]).ι → Type := fun j => {b : Bool // b = true → j = p0}
  let γ' : ∀ j, Fin n → κ' j := fun j _ => ⟨false, by simp⟩
  let a2 : Asked σ ((T.next σ κ γ fun _ => [[]]).next σ κ' γ' fun _ => [[]]) := .next a1 κ' γ' (fun _ => [[]]) 1 le_rfl fun _ => keeps_one σ
  have z2 : ∀ (k : κ i) (k' : κ' ⟨i, k⟩) r, zs (((T.next σ κ γ fun _ => [[]]).next σ κ' γ' fun _ => [[]]).left ⟨⟨i, k⟩, k'⟩) r = 0 := fun k k' r => by
    show zs (group (γ' ⟨i, k⟩) k' (done (σ n) [[]] ((T.next σ κ γ fun _ => [[]]).left ⟨i, k⟩))) r = 0
    rw [group_num, done_one, z1]; simp
  let y := w.often a2 ⟨p1, ⟨false, by simp⟩⟩
  have all : ∀ (k : κ i) (k' : κ' ⟨i, k⟩), w.often a2 ⟨⟨i, k⟩, k'⟩ = y := fun k k' => w.same_left a2 _ _ fun r => by rw [z2, z2]
  have e0 : w.often a1 p0 = 2 * y := by
    rw [← w.often_stays a1 κ' γ' (fun _ => [[]]) 1 le_rfl (fun _ => keeps_one σ) p0, Finset.sum_congr rfl fun k' _ => all _ k', Finset.sum_const, Finset.card_univ,
      show Fintype.card (κ' p0) = 2 from (Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ _ => rfl)).trans Fintype.card_bool]; simp
  have e1 : w.often a1 p1 = y := by
    rw [← w.often_stays a1 κ' γ' (fun _ => [[]]) 1 le_rfl (fun _ => keeps_one σ) p1, Finset.sum_congr rfl fun k' _ => all _ k', Finset.sum_const, Finset.card_univ,
      show Fintype.card (κ' p1) = 1 from Fintype.card_eq_one_iff.mpr ⟨⟨false, by simp⟩, fun ⟨b, hb⟩ => Subtype.ext (by cases b; rfl; exact absurd (hb rfl) ne)⟩]; simp
  have y0 : y = 0 := by have := w.same_left a1 p0 p1 fun r => by rw [z1, z1]
                        rw [e0, e1] at this; linarith
  rw [← w.often_stays a κ γ (fun _ => [[]]) 1 le_rfl (fun _ => keeps_one σ) i]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [show w.often (.next a κ γ (fun _ => [[]]) 1 le_rfl fun _ => keeps_one σ) ⟨i, k⟩ = w.often a1 p1 from w.same_left a1 _ _ fun r => by rw [z1, z1], e1, y0]

/-- where all but one of what an answer goes on to be are empty, that one comes as often as the answer did -/
theorem goes_on {T : Trial n} (a : Asked σ T) (κ : T.ι → Type) [∀ i, Fintype (κ i)] (γ : ∀ i, Fin n → κ i) (S : T.ι → List (List (Step n (m n)))) (c : ℕ) (hc : 1 ≤ c) (hS : ∀ i, KeepsTheTable σ (S i) c) (i : T.ι) (k : κ i)
    (h : ∀ k', k' ≠ k → ∀ r, zs ((T.next σ κ γ S).left ⟨i, k'⟩) r = 0) : w.often (.next a κ γ S c hc hS) ⟨i, k⟩ = w.often a i := by
  rw [← w.often_stays a κ γ S c hc hS i, Finset.sum_eq_single k (fun k' _ hk => w.nothing_comes _ _ (h k' hk)) (by simp)]
end World

/-! ## 3. Every trial -/

namespace World
variable {σ} (w : World σ)

/-- runs that carry one heap to another, as many times over as is wanted -/
theorem carry_many (hσ : Joined (σ n)) {L : Type} [Fintype L] (F G : L → List (Bits n)) (e : ∀ i, self (F i) = self (G i)) :
    ∃ (S : L → List (List (Step n (m n)))) (c : ℕ), 1 ≤ c ∧ (∀ i, KeepsTheTable σ (S i) c) ∧ ∀ i r, zs (done (σ n) (S i) (F i)) r = c * zs (G i) r := by
  classical
  choose S c hc hS hG _ using fun i => carried σ hσ (F i) (G i) (e i)
  have ms : ∀ (k : ℕ) (S : List (List (Step n (m n)))), Ms (σ n) (List.replicate k S).flatten = (k : ℂ) • Ms (σ n) S := fun k S => by
    induction k with
    | zero => simp [Ms]
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, Simple.Ms_append, ih]; push_cast; rw [add_smul, one_smul, add_comm]
  have num : ∀ (k : ℕ) (S : List (List (Step n (m n)))) H, zs (done (σ n) (List.replicate k S).flatten H) = (k : ℂ) • zs (done (σ n) S H) := fun k S H => by
    rw [Simple.done_is, Simple.done_is, ms, smul_mulVec]
  let k : L → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, c j
  have full : ∀ i, k i * c i = ∏ j, c j := fun i => Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  refine ⟨fun i => (List.replicate (k i) (S i)).flatten, ∏ j, c j, Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => by have := hc i; omega), fun i E H => ?_, fun i r => ?_⟩
  · have : (cross2 (done (σ n) (List.replicate (k i) (S i)).flatten E) (done (σ n) (List.replicate (k i) (S i)).flatten H) : ℝ) = (k i * k i) * cross2 (done (σ n) (S i) E) (done (σ n) (S i) H) := by
      rw [cross_is, cross_is, num, num, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, star_def, conj_natCast, ← mul_assoc, show (k i : ℂ) * k i = ((k i * k i : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; ring
    have h : cross2 (done (σ n) (List.replicate (k i) (S i)).flatten E) (done (σ n) (List.replicate (k i) (S i)).flatten H) = (k i * k i) * cross2 (done (σ n) (S i) E) (done (σ n) (S i) H) := by exact_mod_cast this
    rw [h, hS i E H, ← full i]; push_cast; ring
  · rw [num, Pi.smul_apply, num_of_reads _ _ _ (hG i) r, ← full i, smul_eq_mul]; push_cast; ring

/-- the question "which answer's rings?", asked first -/
noncomputable def inWhich (H : List (Bits n)) (live : self H ≠ 0) {κ₀ : Type} [Fintype κ₀] (γ₀ : Fin n → κ₀) : Asked σ (Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => κ₀) (fun _ => γ₀) fun _ => [[]]) :=
  .next (.start H live) (fun _ => κ₀) (fun _ => γ₀) (fun _ => [[]]) 1 le_rfl fun _ => keeps_one σ

theorem inWhich_left (H : List (Bits n)) {κ₀ : Type} [Fintype κ₀] [DecidableEq κ₀] (γ₀ : Fin n → κ₀) (u : Unit) (k : κ₀) (s : Fin n) :
    zs ((Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => κ₀) (fun _ => γ₀) fun _ => [[]]).left ⟨u, k⟩) s = if γ₀ s = k then 2 * zs H s else 0 := by
  show zs (group γ₀ k (done (σ n) [[]] H)) s = _; rw [group_num, done_one]

/-- **As much room as is wanted.** Any trial has a fellow on more rings, with the same rates, and with sixteen times the score left with each answer -/
theorem room_enough (hσ : ∀ n, Joined (σ n)) {T : Trial n} (a : Asked σ T) (K : ℕ) : ∃ (M : ℕ) (U : Trial M) (b : Asked σ U) (β : T.ι ≃ U.ι), K ≤ M ∧ 0 < M ∧ ∀ i, w.often a i = w.often b (β i) ∧ self (U.left (β i)) = 16 * self (T.left i) := by
  classical
  have live := always_live σ a
  have ne : Nonempty T.ι := by by_contra h; rw [not_nonempty_iff] at h; simp at live
  -- the answers' parts laid out side by side, each in rings of its own
  let L := Fintype.card T.ι
  let f : T.ι ≃ Fin L := Fintype.equivFin T.ι
  have L0 : 0 < L := Fintype.card_pos
  let R := n + (K + 1)
  let φ : Fin L × Fin R ≃ Fin (L * R) := finProdFinEquiv
  choose g hg using fun (j : T.ι) => whole (T.left j)
  let g' : T.ι → Fin R → GaussianInt := fun j r => if h : (r : ℕ) < n then g j ⟨r, h⟩ else 0
  let x : T.ι → Fin R → ℂ := fun j r => if h : (r : ℕ) < n then zs (T.left j) ⟨r, h⟩ else 0
  have hx : ∀ j r, x j r = g' j r := fun j r => by simp only [x, g']; split_ifs; exacts [hg _ _, by simp]
  have xsum : ∀ j, ∑ r, normSq (x j r) = 2 * self (T.left j) := fun j => by
    rw [Fin.sum_univ_add, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin (K + 1)))) fun r _ => by simp [x], add_zero, self_sum]
    simp [x]; ring
  let G : List (Bits (L * R)) := heap fun t => g' (f.symm (φ.symm t).1) (φ.symm t).2
  have G_num : ∀ j r, zs G (φ (f j, r)) = 2 * x j r := fun j r => by rw [heap_num, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hx]
  have tot : (self G : ℝ) = 4 * ∑ j, (self (T.left j) : ℝ) := by
    rw [self_sum, ← Equiv.sum_comp φ, Fintype.sum_prod_type, ← Equiv.sum_comp f, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [G_num, normSq_mul]; rw [← Finset.mul_sum, xsum]; norm_num; ring
  have liveG : self G ≠ 0 := fun h => by rw [h, Int.cast_zero] at tot; linarith
  -- ask first "in whose rings?"
  let γ₀ : Fin (L * R) → T.ι := fun t => f.symm (φ.symm t).1
  let U0 := Trial.next σ ⟨Unit, inferInstance, fun _ => G⟩ (fun _ => T.ι) (fun _ => γ₀) fun _ => [[]]
  let b0 : Asked σ U0 := inWhich (σ := σ) G liveG γ₀
  have U0_num : ∀ (p : U0.ι) j r, zs (U0.left p) (φ (f j, r)) = if j = p.2 then 4 * x j r else 0 := fun p j r => by
    refine (inWhich_left (σ := σ) G γ₀ p.1 p.2 _).trans ?_
    rw [show γ₀ (φ (f j, r)) = j by simp [γ₀], G_num]; split_ifs <;> ring
  have U0_self : ∀ p : U0.ι, (self (U0.left p) : ℝ) = 16 * self (T.left p.2) := fun p => by
    rw [self_sum, ← Equiv.sum_comp φ, Fintype.sum_prod_type, ← Equiv.sum_comp f, Finset.sum_eq_single p.2 (fun j _ hj => Finset.sum_eq_zero fun r _ => by rw [U0_num, if_neg hj, map_zero]) (by simp),
      Finset.sum_congr rfl fun r _ => by rw [U0_num, if_pos rfl, normSq_mul], ← Finset.mul_sum, xsum]; norm_num; ring
  let β0 : T.ι ≃ U0.ι := ⟨fun j => ⟨(), j⟩, fun p => p.2, fun _ => rfl, fun _ => rfl⟩
  refine ⟨L * R, U0, b0, β0, ?_, by positivity, fun i => ⟨?_, by exact_mod_cast U0_self ⟨(), i⟩⟩⟩
  · calc K ≤ R := by omega
      _ ≤ L * R := Nat.le_mul_of_pos_left _ L0
  -- then carry what is left with each answer to the same rings: nothing tells that from the trial we have
  let J : U0.ι → List (Bits (L * R)) := fun p => heap fun t => if (φ.symm t).1 = ⟨0, L0⟩ then 2 * g' p.2 (φ.symm t).2 else 0
  have J_num : ∀ (p : U0.ι) l r, zs (J p) (φ (l, r)) = if l = ⟨0, L0⟩ then 4 * x p.2 r else 0 := fun p l r => by
    show zs (heap _) _ = _
    rw [heap_num, Equiv.symm_apply_apply]; split_ifs
    · rw [hx, map_mul, map_ofNat]; ring
    · simp
  have same : ∀ p : U0.ι, self (U0.left p) = self (J p) := fun p => by
    have : (self (U0.left p) : ℝ) = self (J p) := by
      rw [self_sum, self_sum, ← Equiv.sum_comp φ, ← Equiv.sum_comp φ (fun t => normSq (zs (J p) t)), Fintype.sum_prod_type, Fintype.sum_prod_type, ← Equiv.sum_comp f,
        Finset.sum_eq_single p.2 (fun j _ hj => Finset.sum_eq_zero fun r _ => by rw [U0_num, if_neg hj, map_zero]) (by simp),
        Finset.sum_eq_single (⟨0, L0⟩ : Fin L) (fun l _ hl => Finset.sum_eq_zero fun r _ => by rw [J_num, if_neg hl, map_zero]) (by simp)]
      congr 1; exact Finset.sum_congr rfl fun r _ => by rw [U0_num, J_num, if_pos rfl, if_pos rfl]
    exact_mod_cast this
  obtain ⟨S, c, hc, hS, hJ⟩ := carry_many (hσ (L * R)) U0.left J same
  let b : Asked σ (U0.next σ (fun _ => Unit) (fun _ _ => ()) S) := .next b0 (fun _ => Unit) (fun _ _ => ()) S c hc hS
  let β : T.ι ≃ (Σ _ : U0.ι, Unit) := ⟨fun j => ⟨⟨(), j⟩, ()⟩, fun p => p.1.2, fun _ => rfl, fun _ => rfl⟩
  have num : ∀ (j : T.ι) l r, zs ((U0.next σ (fun _ => Unit) (fun _ _ => ()) S).left (β j)) (φ (l, r)) = 2 * (c * if l = ⟨0, L0⟩ then 4 * x j r else 0) := fun j l r => by
    show zs (group (fun _ => ()) () (done (σ (L * R)) (S ⟨(), j⟩) (U0.left ⟨(), j⟩))) (φ (l, r)) = _
    rw [group_num, if_pos rfl]; exact congrArg (2 * ·) ((hJ ⟨(), j⟩ _).trans (congrArg ((c : ℂ) * ·) (J_num ⟨(), j⟩ l r)))
  have A : Alike T (U0.next σ (fun _ => Unit) (fun _ _ => ()) S) β := by
    refine alike_of_num T (U0.next σ (fun _ => Unit) (fun _ _ => ()) S) β (fun r => φ (⟨0, L0⟩, Fin.castAdd (K + 1) r)) (fun r s h => Fin.castAdd_injective _ _ (Prod.mk.inj (φ.injective h)).2) 1 (8 * c) le_rfl (by omega) (fun j r => ?_) fun j t ht => ?_
    · refine (congrArg (((1 : ℕ) : ℂ) * ·) (num j _ _)).trans ?_
      show ((1 : ℕ) : ℂ) * _ = _
      rw [if_pos rfl, show x j (Fin.castAdd (K + 1) r) = zs (T.left j) r by simp [x]]; push_cast; ring
    · obtain ⟨⟨l, r⟩, rfl⟩ := φ.surjective t
      refine (num j l r).trans ?_
      by_cases hl : l = ⟨0, L0⟩
      · have : ¬ (r : ℕ) < n := fun h => ht ⟨r, h⟩ (by rw [hl]; congr)
        rw [if_pos hl, show x j r = 0 by simp [x, this]]; ring
      · rw [if_neg hl]; ring
  exact (w.often_alike a b β A i).trans (w.goes_on b0 (fun _ => Unit) (fun _ _ => ()) S c hc hS ⟨(), i⟩ () fun k' hk => absurd rfl hk)

/-- **Even them out, and count.** Let each answer leave so many eights of score, and let there be a ring for each. Spread what the answer leaves over that many rings, the same on each, and ask which. Then carry it to the first ring. Now every answer that leaves anything leaves the very same thing, so each comes as often as the next, and it only remains to count -/
theorem even_out_and_count (hσ : Joined (σ n)) {T : Trial n} (a : Asked σ T) (n0 : 0 < n) (N : T.ι → ℕ) (hN : ∀ i, self (T.left i) = 8 * N i) (room : ∀ i, N i ≤ n) (i : T.ι) : w.often a i = N i / ∑ j, (N j : ℝ) := by
  classical
  -- spread
  let J : T.ι → List (Bits n) := fun i => heap fun t => if (t : ℕ) < N i then 2 else 0
  have J_num : ∀ i t, zs (J i) t = if (t : ℕ) < N i then 4 else 0 := fun i t => by
    show zs (heap _) t = _
    rw [heap_num]; split_ifs
    · rw [map_ofNat]; norm_num
    · simp
  have same : ∀ i, self (T.left i) = self (J i) := fun i => by
    have : (self (T.left i) : ℝ) = self (J i) := by
      have e : ∀ t : Fin n, normSq (zs (J i) t) = if (t : ℕ) < N i then 16 else 0 := fun t => by rw [J_num]; split_ifs; exacts [by norm_num, map_zero _]
      have card : (Finset.univ.filter fun t : Fin n => (t : ℕ) < N i).card = N i := by
        rw [← Finset.card_map Fin.valEmbedding, show (Finset.univ.filter fun t : Fin n => (t : ℕ) < N i).map Fin.valEmbedding = Finset.range (N i) from ?_, Finset.card_range]
        ext t; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
        exact ⟨fun ⟨s, hs, e⟩ => e ▸ hs, fun h => ⟨⟨t, by have := room i; omega⟩, h, rfl⟩⟩
      rw [hN, self_sum, Finset.sum_congr rfl fun t _ => e t, ← Finset.sum_filter, Finset.sum_const, card, nsmul_eq_mul]; push_cast; ring
    exact_mod_cast this
  obtain ⟨S, c, hc, hS, hJ⟩ := carry_many hσ T.left J same
  let κ : T.ι → Type := fun i => Fin (N i - 1 + 1)
  let γ : ∀ i, Fin n → κ i := fun i t => ⟨min t (N i - 1), by omega⟩
  let b : Asked σ (T.next σ κ γ S) := .next a κ γ S c hc hS
  have num : ∀ (i : T.ι) (k : κ i) t, zs ((T.next σ κ γ S).left ⟨i, k⟩) t = if (t : ℕ) = k ∧ (k : ℕ) < N i then 8 * (c : ℂ) else 0 := fun i k t => by
    show zs (group (γ i) k (done (σ n) (S i) (T.left i))) t = _
    rw [group_num, hJ, J_num]
    have hk := k.2; have ht := t.2; have hr := room i
    by_cases h1 : (t : ℕ) = k ∧ (k : ℕ) < N i
    · rw [if_pos (Fin.ext (by show min (t : ℕ) (N i - 1) = k; omega)), if_pos (by omega), if_pos h1]; ring
    · rw [if_neg h1]
      by_cases h2 : γ i t = k
      · have h2' : min (t : ℕ) (N i - 1) = k := congrArg Fin.val h2
        rw [if_pos h2, if_neg (by omega)]; ring
      · rw [if_neg h2]
  -- carry to the first ring
  let P := T.next σ κ γ S
  let F : P.ι → List (Bits n) := fun p => if (p.2 : ℕ) < N p.1 then heap (Pi.single ⟨0, n0⟩ (4 * (c : GaussianInt))) else []
  have F_num : ∀ (p : P.ι) t, zs (F p) t = if (t : ℕ) = 0 ∧ (p.2 : ℕ) < N p.1 then 8 * (c : ℂ) else 0 := fun p t => by
    show zs (if _ then _ else _) t = _
    by_cases h : (p.2 : ℕ) < N p.1
    · rw [if_pos h, heap_num]
      by_cases t0 : (t : ℕ) = 0
      · obtain rfl : t = ⟨0, n0⟩ := Fin.ext t0
        rw [Pi.single_eq_same, if_pos ⟨rfl, h⟩, map_mul, map_ofNat, map_natCast]; ring
      · rw [Pi.single_eq_of_ne (fun e => t0 (by rw [e])), if_neg fun h => t0 h.1]; simp
    · rw [if_neg h, if_neg fun h' => h h'.2]; simp [zs]
  have numP : ∀ (p : P.ι) t, zs (P.left p) t = if (t : ℕ) = p.2 ∧ (p.2 : ℕ) < N p.1 then 8 * (c : ℂ) else 0 := fun p t => num p.1 p.2 t
  have sameP : ∀ p : P.ι, self (P.left p) = self (F p) := fun p => by
    have : (self (P.left p) : ℝ) = self (F p) := by
      rw [self_sum, self_sum]; congr 1
      by_cases h : (p.2 : ℕ) < N p.1
      · have hr := room p.1
        rw [Finset.sum_eq_single (⟨p.2, by omega⟩ : Fin n) (fun t _ ht => by rw [numP, if_neg fun h' => ht (Fin.ext h'.1), map_zero]) (by simp),
          Finset.sum_eq_single (⟨0, n0⟩ : Fin n) (fun t _ ht => by rw [F_num, if_neg fun h' => ht (Fin.ext h'.1), map_zero]) (by simp),
          numP, F_num, if_pos ⟨rfl, h⟩, if_pos ⟨rfl, h⟩]
      · rw [Finset.sum_eq_zero fun t _ => by rw [numP, if_neg fun h' => h h'.2, map_zero],
          Finset.sum_eq_zero fun t _ => by rw [F_num, if_neg fun h' => h h'.2, map_zero]]
    exact_mod_cast this
  obtain ⟨S', c', hc', hS', hF⟩ := carry_many hσ P.left F sameP
  let d : Asked σ (P.next σ (fun _ => Unit) (fun _ _ => ()) S') := .next b (fun _ => Unit) (fun _ _ => ()) S' c' hc' hS'
  have last : ∀ (p : P.ι) t, zs ((P.next σ (fun _ => Unit) (fun _ _ => ()) S').left ⟨p, ()⟩) t = 2 * (c' * zs (F p) t) := fun p t => by
    show zs (group (fun _ => ()) () (done (σ n) (S' p) (P.left p))) t = _
    rw [group_num, if_pos rfl, hF]
  have db : ∀ p : P.ι, w.often d ⟨p, ()⟩ = w.often b p := fun p => w.goes_on b (fun _ => Unit) (fun _ _ => ()) S' c' hc' hS' p () fun k' hk => absurd rfl hk
  -- each comes as often as the next
  have alike : ∀ p q : P.ι, (p.2 : ℕ) < N p.1 → (q.2 : ℕ) < N q.1 → w.often b p = w.often b q := fun p q hp hq => by
    rw [← db, ← db]
    exact w.same_left d _ _ fun t => by
      refine (last p t).trans (Eq.trans ?_ (last q t).symm); rw [F_num, F_num]; simp only [hp, hq, and_true]
  have never : ∀ p : P.ι, ¬ (p.2 : ℕ) < N p.1 → w.often b p = 0 := fun p hp => w.nothing_comes b p fun t => by
    obtain ⟨i, k⟩ := p; exact (num i k t).trans (if_neg fun h => hp h.2)
  -- count
  obtain ⟨y, hy⟩ : ∃ y : ℝ, ∀ p : P.ι, (p.2 : ℕ) < N p.1 → w.often b p = y := by
    by_cases h : ∃ q : P.ι, (q.2 : ℕ) < N q.1
    · obtain ⟨q, hq⟩ := h; exact ⟨w.often b q, fun p hp => alike p q hp hq⟩
    · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ h⟩
  have each : ∀ i, w.often a i = N i * y := fun i => by
    rw [← w.often_stays a κ γ S c hc hS i]
    show ∑ k : Fin (N i - 1 + 1), w.often b ⟨i, k⟩ = _
    by_cases h : N i = 0
    · rw [show (N i : ℝ) = 0 by exact_mod_cast h, zero_mul]; exact Finset.sum_eq_zero fun k _ => never ⟨i, k⟩ (by show ¬ (k : ℕ) < N i; omega)
    · rw [Finset.sum_congr rfl fun k _ => hy ⟨i, k⟩ (by show (k : ℕ) < N i; have := k.2; omega), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show N i - 1 + 1 = N i by omega]
  have all := (w.often_one a).2
  simp only [each] at all ⊢
  rw [← Finset.sum_mul] at all
  have ne : ∑ j, (N j : ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at all; exact zero_ne_one all
  rw [eq_div_iff ne, mul_assoc, mul_comm y, all, mul_one]

/-- **Every trial.** However many questions have been asked, each one chosen by the answers before it, each answer comes as often as its share: what its part scores against itself, out of what all the parts score -/
theorem every_trial (hσ : ∀ n, Joined (σ n)) {T : Trial n} (a : Asked σ T) (i : T.ι) : w.often a i = shareOf T i := by
  classical
  have nn : ∀ i, 0 ≤ self (T.left i) := fun i => by exact_mod_cast self0 (T.left i)
  have cast : ∀ i, ((self (T.left i)).toNat : ℝ) = self (T.left i) := fun i => by exact_mod_cast Int.toNat_of_nonneg (nn i)
  obtain ⟨M, U, b, β, hK, M0, h⟩ := w.room_enough hσ a (∑ j, 2 * (self (T.left j)).toNat)
  have := w.even_out_and_count (hσ M) b M0 (fun q => 2 * (self (T.left (β.symm q))).toNat)
    (fun q => by have := (h (β.symm q)).2; rw [Equiv.apply_symm_apply] at this; rw [this]; push_cast; rw [Int.toNat_of_nonneg (nn _)]; ring)
    (fun q => (Finset.single_le_sum (f := fun j => 2 * (self (T.left j)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (β.symm q))).trans hK) (β i)
  rw [(h i).1, this, ← Equiv.sum_comp β, shareOf]
  simp only [Equiv.symm_apply_apply]; push_cast; simp only [cast]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- the same, as a count: of the first `M` trials, those with answer `i`, out of `M`, comes to the share -/
theorem every_trial_counted (hσ : ∀ n, Joined (σ n)) {T : Trial n} (a : Asked σ T) (i : T.ι) : RateOf (w.comes a) i (shareOf T i) := by rw [← w.every_trial hσ a i]; exact w.often_is a i

/-- **As quantum theory says.** Do any runs that keep the table, and ask which group. Each answer is some runs merged, and it comes, trial after trial, at the rate `tr (ρ A)` -/
theorem as_quantum_theory_says (hσ : ∀ n, Joined (σ n)) (H : List (Bits n)) (live : self H ≠ 0) {κ : Type} [Fintype κ] (γ : Fin n → κ) (S : List (List (Step n (m n)))) (c : ℕ) (hc : 1 ≤ c) (hS : KeepsTheTable σ S c) :
    ∃ E : κ → List (List (Step n (m n))), (∀ k G, group γ k (done (σ n) S G) = done (σ n) (E k) G) ∧
      ∀ k, RateOf (fun j => (w.comes (.next (.start H live) (fun _ => κ) (fun _ => γ) (fun _ => S) c hc fun _ => hS) j).2) k (ρ [H] * A (σ n) (4 * c ^ 2) [E k]).trace.re := by
  classical
  choose u hu using fun k => it_is_runs_merged σ γ k
  have two : ∀ k (G : List (Bits n)), done (σ n) [[], u k] (done (σ n) S G) = done (σ n) (S ++ S.map (· ++ u k)) G := fun k G => by
    have e : ∀ w x, steps (σ n) (w ++ u k) x = steps (σ n) (u k) (steps (σ n) w x) := fun w x => List.foldl_append
    show (done (σ n) S G).map (steps (σ n) []) ++ ((done (σ n) S G).map (steps (σ n) (u k)) ++ []) = _
    rw [List.append_nil, show (done (σ n) S G).map (steps (σ n) []) = done (σ n) S G from List.map_id _]
    simp only [done, List.flatMap_append, List.map_flatMap, List.flatMap_map, List.map_map]
    congr 1; exact congrArg (S.flatMap ·) (funext fun w => List.map_congr_left fun x _ => (e w x).symm)
  refine ⟨fun k => S ++ S.map (· ++ u k), fun k G => (hu k _).trans (two k G), fun k => ?_⟩
  let a : Asked σ _ := .next (.start H live) (fun _ => κ) (fun _ => γ) (fun _ => S) c hc fun _ => hS
  have r1 := w.every_trial_counted hσ a ⟨(), k⟩
  have v : shareOf (Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => κ) (fun _ => γ) fun _ => S) ⟨(), k⟩ = (ρ [H] * A (σ n) (4 * c ^ 2) [S ++ S.map (· ++ u k)]).trace.re := by
    have t := next_all σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => κ) (fun _ => γ) (fun _ => S) c fun _ => hS
    have t' : ∑ p, (self ((Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => κ) (fun _ => γ) fun _ => S).left p) : ℝ) = 4 * c ^ 2 * self H := t.trans (by congr 1; exact Fintype.sum_unique _)
    refine (congrArg ((self (group γ k (done (σ n) S H)) : ℝ) / ·) t').trans ?_
    rw [← Simple.share_is, ofReal_re, hu, two, share]; simp
  rw [← v]
  unfold RateOf at r1 ⊢
  refine r1.congr fun M => ?_
  congr 3; ext j
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  exact ⟨fun h => by rw [h], fun h => Sigma.ext rfl (heq_of_eq h)⟩

end World
end along

/-! ## 4. One clause -/

section clause
variable {n n' : ℕ} {m : ℕ → ℕ} (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n))

open Classical in
/-- how often `i` has come in the first `M` -/
noncomputable def soFar {ι : Type} (x : ℕ → ι) (i : ι) (M : ℕ) : ℝ := (((Finset.range M).filter fun j => x j = i).card : ℝ) / M

theorem soFar_mem {ι : Type} (x : ℕ → ι) (i : ι) (M : ℕ) : soFar x i M ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨by unfold soFar; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  have := Finset.card_filter_le (Finset.range M) fun j => x j = i
  rw [Finset.card_range] at this; exact_mod_cast this

/-- **The one clause.** Whatever is asked, one answer comes each time. Where nothing tells two trials apart, answer by answer, as far as they have been recorded, fellow answers have come as often, but for a difference that goes to nought. That there is a rate is not said -/
structure OneClause where
  comes : ∀ {n : ℕ} {T : Trial n}, Asked σ T → ℕ → T.ι
  asOften : ∀ {n n' : ℕ} {T' T : Trial n} {U' U : Trial n'} {a' : Asked σ T'} {a : Asked σ T} {b' : Asked σ U'} {b : Asked σ U} {π : T'.ι → T.ι} {π' : U'.ι → U.ι} (β : T.ι ≃ U.ι),
    Through σ a' a π → Through σ b' b π' → Alike T U β → ∀ i, Tendsto (fun M => soFar (fun j => π (comes a' j)) i M - soFar (fun j => π' (comes b' j)) (β i) M) atTop (𝓝 0)

variable {σ}

/-- read along what settles everything, it is a world of the kind had before -/
noncomputable def OneClause.world (w : OneClause σ) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) : @World ⟨U, inferInstance, hU⟩ m σ :=
  letI : Along := ⟨U, inferInstance, hU⟩
  { comes := w.comes
    settled := fun a i => by
      have h : (U.map (soFar (w.comes a) i) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 1) := by
        rw [le_principal_iff]; exact Filter.univ_mem' (f := (U : Filter ℕ)) fun M => soFar_mem _ _ M
      obtain ⟨q, -, hq⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
      exact ⟨q, hq⟩
    fact := fun β h h' al i q hq => by
      have d := (w.asOften β h h' al i).mono_left hU
      have := Filter.Tendsto.sub hq d
      simp only [sub_zero] at this
      exact this.congr fun M => sub_sub_cancel _ _ }

/-- **Every rate settles, and it is the share.** From the one clause -/
theorem every_rate (w : OneClause σ) (hσ : ∀ n, Joined (σ n)) {T : Trial n} (a : Asked σ T) (i : T.ι) : Minimal.RateOf (w.comes a) i (shareOf T i) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU => ?_
  letI : Along := ⟨U, inferInstance, hU⟩
  exact (w.world U hU).every_trial_counted hσ a i

/-- **There is such a world,** and the clause says no less than what was asked before: any world of the old kind meets it -/
theorem of_the_old (w : Minimal.World σ) : ∃ v : OneClause σ, ∀ {n : ℕ} {T : Trial n} (a : Asked σ T), v.comes a = w.comes a :=
  ⟨⟨w.comes, fun {_ _ T' T U' U a' a b' b π π'} β h h' al i => by
    have e := Minimal.rates_under (w.often_is a') π i
    have := e.sub (w.fact β h h' al i _ e)
    rw [sub_self] at this; exact this⟩, fun _ => rfl⟩

/-- and any that meets it is a world of the old kind -/
theorem to_the_old (w : OneClause σ) (hσ : ∀ n, Joined (σ n)) : ∃ v : Minimal.World σ, ∀ {n : ℕ} {T : Trial n} (a : Asked σ T), v.comes a = w.comes a := by
  refine ⟨⟨w.comes, fun a i => ⟨_, every_rate w hσ a i⟩, fun {_ _ T' T U' U a' a b' b π π'} β h h' al i q hq => ?_⟩, fun _ => rfl⟩
  have := Filter.Tendsto.sub hq (w.asOften β h h' al i)
  simp only [sub_zero] at this
  exact this.congr fun M => sub_sub_cancel _ _

end clause
end Minimal.LongRun
#print axioms Minimal.LongRun.every_rate
#print axioms Minimal.LongRun.of_the_old
#print axioms Minimal.LongRun.to_the_old
