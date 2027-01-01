/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import HowOften

/-!
**The last three from one fact.**
Trials are run one after another. Each time one answer comes, and how often is counted: so many of the first `M`, out of `M`, as `M` grows. It is put in that this settles. Then one thing is asked: how often each answer comes is a fact about the trial at that point. It goes by what the trial leaves with each answer, and not by what is asked later, what was done before, or what the answers and rings are called.
From that the three rules of `HowOften.lean` follow, and so each answer comes as often as its share.
-/

set_option autoImplicit false

open Matrix Complex Filter Topology
open scoped ComplexOrder

namespace Minimal

open Simple (Bits turn Step step steps score self done zs z val Ms Joined share ρ A)

variable {n n' : ℕ} {m : ℕ → ℕ} (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n))

/-! ## 1. Trials -/

/-- **a trial, as far as it has gone:** the answers that there can be, and what is left with each -/
structure Trial (n : ℕ) where
  ι : Type
  fin : Fintype ι
  left : ι → List (Bits n)
attribute [instance] Trial.fin

open Classical in
/-- what is left when the answer is group `k` of the rings: each way, and each way again with all the other rings turned half round, so that they cancel -/
noncomputable def group {κ : Type} (γ : Fin n → κ) (k : κ) (H : List (Bits n)) : List (Bits n) := H ++ H.map fun x r => if γ r = k then x r else turn (turn (x r))

/-- **the next question.** With answer `i`, do the merged runs `S i`, and ask which group of rings, by `γ i`. What is asked may go by the answer that came -/
noncomputable def Trial.next (T : Trial n) (κ : T.ι → Type) [∀ i, Fintype (κ i)] (γ : ∀ i, Fin n → κ i) (S : T.ι → List (List (Step n (m n)))) : Trial n where
  ι := Σ i, κ i
  fin := inferInstance
  left p := group (γ p.1) p.2 (done (σ n) (S p.1) (T.left p.1))

/-- **what may be asked:** begin from a heap that does not cancel, and ask one question after another. The runs keep the table, as many times over for every answer -/
inductive Asked : Trial n → Type 1
  | start (H : List (Bits n)) (live : self H ≠ 0) : Asked ⟨Unit, inferInstance, fun _ => H⟩
  | next {T : Trial n} (a : Asked T) (κ : T.ι → Type) [∀ i, Fintype (κ i)] (γ : ∀ i, Fin n → κ i) (S : T.ι → List (List (Step n (m n)))) (c : ℕ) (hc : 1 ≤ c) (hS : ∀ i, KeepsTheTable σ (S i) c) : Asked (T.next σ κ γ S)

/-- `a'` goes on from `a`, and `π` says which answer of `a` had come -/
inductive Through : ∀ {T' T : Trial n}, Asked σ T' → Asked σ T → (T'.ι → T.ι) → Prop
  | here {T : Trial n} (a : Asked σ T) : Through a a id
  | on {T' T : Trial n} {a' : Asked σ T'} {a : Asked σ T} {π : T'.ι → T.ι} (h : Through a' a π) (κ : T'.ι → Type) [∀ i, Fintype (κ i)] (γ : ∀ i, Fin n → κ i) (S : T'.ι → List (List (Step n (m n)))) (c : ℕ) (hc : 1 ≤ c)
      (hS : ∀ i, KeepsTheTable σ (S i) c) : Through (.next a' κ γ S c hc hS) a fun p => π p.1

/-- **nothing tells the two trials apart, answer by answer.** Every test of every ring reads the same with each answer of the one as with its fellow in the other, so many times over. A ring more, that reads nothing with any answer, is let pass -/
def Alike (T : Trial n) (U : Trial n') (β : T.ι ≃ U.ι) : Prop :=
  ∃ (e : Fin n → Fin n') (c d : ℕ), Function.Injective e ∧ 1 ≤ c ∧ 1 ≤ d ∧ ∀ i, (∀ r E, (c : ℤ) * cross2 E (atRing (e r) (U.left (β i))) = d * cross2 E (atRing r (T.left i))) ∧ ∀ t, (∀ r, t ≠ e r) → ∀ E, cross2 E (atRing t (U.left (β i))) = 0

/-! ## 2. How often, counted -/

open Classical in
/-- `i` comes at the rate `q`: so many of the first `M`, out of `M`, comes to `q` as `M` grows -/
def RateOf {ι : Type} (x : ℕ → ι) (i : ι) (q : ℝ) : Prop := Tendsto (fun M : ℕ => (((Finset.range M).filter fun j => x j = i).card : ℝ) / M) atTop (𝓝 q)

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
  filter_upwards [eventually_gt_atTop 0] with M hM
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

/-! ## 3. Numbers -/

theorem group_num {κ : Type} (γ : Fin n → κ) (k : κ) (H : List (Bits n)) (r : Fin n) [Decidable (γ r = k)] : zs (group γ k H) r = if γ r = k then 2 * zs H r else 0 := by
  classical
  have two : ∀ p, val (turn (turn p)) = - val p := fun p => by rw [Simple.val_turn, Simple.val_turn, ← mul_assoc, I_mul_I]; ring
  have e : zs (H.map fun x r => if γ r = k then x r else turn (turn (x r))) r = if γ r = k then zs H r else - zs H r := by
    induction H with
    | nil => simp [zs]
    | cons x H ih =>
      rw [List.map_cons, Simple.zs_cons, Simple.zs_cons, Pi.add_apply, Pi.add_apply, ih]
      have zx : ∀ y : Bits n, z y r = val (y r) := fun _ => rfl
      rw [zx, zx]; split_ifs with h
      · rfl
      · rw [two]; ring
  rw [group, Simple.zs_append, Pi.add_apply]
  have : zs (H.map fun x r => @ite _ (γ r = k) (Classical.propDecidable _) (x r) (turn (turn (x r)))) r = if γ r = k then zs H r else - zs H r := by convert e
  rw [this]; split_ifs <;> ring

theorem reads_num (E : List (Bits 1)) (H : List (Bits n)) (r : Fin n) : (cross2 E (atRing r H) : ℝ) = (star (zs E 0) * zs H r).re / 2 := by
  rw [cross_is]; congr 2; rw [dotProduct, Fin.sum_univ_one, atRing_num]; rfl

theorem alike_of_num (T : Trial n) (U : Trial n') (β : T.ι ≃ U.ι) (e : Fin n → Fin n') (he : Function.Injective e) (c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : ∀ i r, (c : ℂ) * zs (U.left (β i)) (e r) = d * zs (T.left i) r) (h0 : ∀ i t, (∀ r, t ≠ e r) → zs (U.left (β i)) t = 0) : Alike T U β := by
  refine ⟨e, c, d, he, hc, hd, fun i => ⟨fun r E => ?_, fun t ht E => ?_⟩⟩
  · have : ((c : ℝ)) * cross2 E (atRing (e r) (U.left (β i))) = d * cross2 E (atRing r (T.left i)) := by
      rw [reads_num, reads_num, ← mul_div_assoc, ← mul_div_assoc, ← re_ofReal_mul, ← re_ofReal_mul]
      congr 2; push_cast; linear_combination (star (zs E 0)) * h i r
    exact_mod_cast this
  · have : (cross2 E (atRing t (U.left (β i))) : ℝ) = 0 := by rw [reads_num, h0 i t ht]; simp
    exact_mod_cast this

theorem done_one (H : List (Bits n)) : done (σ n) [[]] H = H := (List.append_nil _).trans (List.map_id H)
theorem keeps_one : KeepsTheTable (n := n) σ [[]] 1 := fun E H => by rw [done_one, done_one]; simp

open Classical in
theorem sum_fst {α : Type} [Fintype α] {κ : α → Type} [∀ i, Fintype (κ i)] (f : (Σ i, κ i) → ℝ) (i : α) : ∑ p with p.1 = i, f p = ∑ k, f ⟨i, k⟩ := by
  rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun k _ => if_neg hj) (by simp)]
  exact Finset.sum_congr rfl fun k _ => if_pos rfl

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

/-! ## 5. Which ring? -/

/-- the plain question "which ring?" -/
noncomputable def which (H : List (Bits n)) (live : self H ≠ 0) : Asked σ (Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => Fin n) (fun _ r => r) fun _ => [[]]) :=
  .next (.start H live) (fun _ => Fin n) (fun _ r => r) (fun _ => [[]]) 1 le_rfl fun _ => keeps_one σ
/-- the question "is it ring `r`?" -/
noncomputable def isIt (H : List (Bits n)) (live : self H ≠ 0) (r : Fin n) : Asked σ (Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => Bool) (fun _ s => decide (s = r)) fun _ => [[]]) :=
  .next (.start H live) (fun _ => Bool) (fun _ s => decide (s = r)) (fun _ => [[]]) 1 le_rfl fun _ => keeps_one σ

/-- what "which ring?" leaves -/
noncomputable abbrev W1 (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)) (H : List (Bits n)) : Trial n := Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => Fin n) (fun _ r => r) fun _ => [[]]
/-- what "is it ring `r`?" leaves -/
noncomputable abbrev I1 (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n)) (H : List (Bits n)) (r : Fin n) : Trial n := Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => Bool) (fun _ s => decide (s = r)) fun _ => [[]]

theorem which_left (H : List (Bits n)) (u : Unit) (t s : Fin n) : zs ((Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => Fin n) (fun _ r => r) fun _ => [[]]).left ⟨u, t⟩) s = if s = t then 2 * zs H s else 0 := by
  show zs (group (fun r => r) t (done (σ n) [[]] H)) s = _; rw [group_num, done_one]
theorem isIt_left (H : List (Bits n)) (r : Fin n) (u : Unit) (b : Bool) (s : Fin n) :
    zs ((Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => Bool) (fun _ s => decide (s = r)) fun _ => [[]]).left ⟨u, b⟩) s = if decide (s = r) = b then 2 * zs H s else 0 := by
  show zs (group (fun s => decide (s = r)) b (done (σ n) [[]] H)) s = _; rw [group_num, done_one]

/-- **how often ring `r` is the answer,** when it is asked which ring -/
noncomputable def ring (n : ℕ) (H : List (Bits n)) (r : Fin n) : ℝ := open Classical in if live : self H ≠ 0 then w.often (which (σ := σ) H live) ⟨(), r⟩ else 0

theorem sum_unit (f : (Σ _ : Unit, Fin n) → ℝ) : ∑ p, f p = ∑ r, f ⟨(), r⟩ := by rw [Fintype.sum_sigma]; simp

/-- ring `r` comes as often when it is asked which ring as when it is asked whether it is that one -/
theorem which_or_isIt (H : List (Bits n)) (live : self H ≠ 0) (r : Fin n) (r' : Fin n) (hr : r ≠ r') : w.often (which (σ := σ) H live) ⟨(), r⟩ = w.often (isIt (σ := σ) H live r) ⟨(), true⟩ := by
  classical
  -- after "is it r?", ask which ring
  let T0 := Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => Bool) (fun _ s => decide (s = r)) fun _ => [[]]
  let κ : T0.ι → Type := fun p => {t : Fin n // (t = r) ↔ p.2 = true}
  let γ : ∀ p, Fin n → κ p := fun p s => if h : (s = r) ↔ p.2 = true then ⟨s, h⟩ else if hb : p.2 = true then ⟨r, by simp [hb]⟩ else ⟨r', by simp [hb, Ne.symm hr]⟩
  let R : Asked σ (T0.next σ κ γ fun _ => [[]]) := .next (isIt (σ := σ) H live r) κ γ (fun _ => [[]]) 1 le_rfl fun _ => keeps_one σ
  let β : (Σ _ : Unit, Fin n) ≃ (Σ p : T0.ι, κ p) :=
    { toFun := fun p => ⟨⟨p.1, decide (p.2 = r)⟩, ⟨p.2, by simp⟩⟩
      invFun := fun p => ⟨p.1.1, p.2.1⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨u, b⟩, ⟨t, ht⟩⟩
        have hb : b = decide (t = r) := by
          simp only at ht; cases b
          · simpa using fun e : t = r => by simpa using ht.mp e
          · simpa using ht.mpr rfl
        subst hb; rfl }
  have num : ∀ (p : T0.ι) (k : κ p) s, zs ((T0.next σ κ γ fun _ => [[]]).left ⟨p, k⟩) s = if γ p s = k then 2 * (if decide (s = r) = p.2 then 2 * zs H s else 0) else 0 := fun p k s => by
    show zs (group (γ p) k (done (σ n) [[]] (T0.left p))) s = _
    rw [group_num, done_one]; congr 2; exact isIt_left H r p.1 p.2 s
  have A : Alike (W1 σ H) (T0.next σ κ γ fun _ => [[]]) β := by
    refine alike_of_num (W1 σ H) (T0.next σ κ γ fun _ => [[]]) β id (fun _ _ h => h) 1 2 le_rfl (by norm_num) (fun p s => ?_) fun _ t h => absurd rfl (h t)
    · obtain ⟨u, t⟩ := p
      change ((1 : ℕ) : ℂ) * zs ((T0.next σ κ γ fun _ => [[]]).left ⟨⟨u, decide (t = r)⟩, ⟨t, by simp⟩⟩) s = ((2 : ℕ) : ℂ) * zs ((W1 σ H).left ⟨u, t⟩) s
      refine (congrArg (((1 : ℕ) : ℂ) * ·) (num ⟨u, decide (t = r)⟩ ⟨t, by simp⟩ s)).trans (Eq.trans ?_ (congrArg (((2 : ℕ) : ℂ) * ·) (which_left (σ := σ) H u t s)).symm)
      show ((1 : ℕ) : ℂ) * _ = ((2 : ℕ) : ℂ) * _
      by_cases st : s = t
      · subst st
        have : γ ⟨u, decide (s = r)⟩ s = ⟨s, by simp⟩ := dif_pos (by simp)
        rw [if_pos this]; simp
      · rw [if_neg st]
        by_cases q : decide (s = r) = decide (t = r)
        · have hs : (s = r) ↔ decide (t = r) = true := by rw [← q]; simp
          have : γ ⟨u, decide (t = r)⟩ s ≠ ⟨t, by simp⟩ := by
            rw [show γ ⟨u, decide (t = r)⟩ s = ⟨s, hs⟩ from dif_pos hs]; exact fun e => st (congrArg Subtype.val e)
          rw [if_neg this]; simp
        · rw [if_neg q]; simp
  have al := w.often_alike (which (σ := σ) H live) R β A ⟨(), r⟩
  rw [al]
  have key : ∀ (b : Bool) (hb : b = true) (k : κ ⟨(), b⟩), w.often R ⟨⟨(), b⟩, k⟩ = w.often (isIt (σ := σ) H live r) ⟨(), b⟩ := fun b hb k => by
    subst hb
    refine w.goes_on (isIt (σ := σ) H live r) κ γ (fun _ => [[]]) 1 le_rfl (fun _ => keeps_one σ) ⟨(), true⟩ k fun k' hk => absurd (Subtype.ext ?_) hk
    exact (k'.2.mpr rfl).trans (k.2.mpr rfl).symm
  have dt : decide (r = r) = true := by simp
  refine (key (decide (r = r)) dt _).trans ?_
  rw [dt]

variable {w}

/-! ### What runs that leave a ring alone do to the rest -/

theorem leaves_apart (S : List (List (Step n (m n)))) (c : ℕ) (r : Fin n) (hS : KeepsTheTable σ S c) (hr : Leaves σ S c r) (H : List (Bits n)) (b : Bool) (s : Fin n) :
    (Ms (σ n) (if b = true then List.replicate c [] else S) *ᵥ fun t => if decide (t = r) = b then 2 * zs H t else 0) s = if decide (s = r) = b then 2 * (Ms (σ n) S *ᵥ zs H) s else 0 := by
  have row : ∀ G : List (Bits n), (Ms (σ n) S *ᵥ zs G) r = c * zs G r := fun G => by
    have := num_of_reads c _ _ (hr G) 0; rwa [atRing_num, atRing_num, Simple.done_is] at this
  -- what stands at `r` alone stays there
  have col : ∀ t, t ≠ r → (Ms (σ n) S *ᵥ zs (heap (Pi.single r 1))) t = 0 := fun t ht => by
    have k := hS (heap (Pi.single r 1)) (heap (Pi.single r 1))
    rw [cross_self, cross_self] at k
    have k' := congrArg (Int.cast (R := ℝ)) k
    push_cast at k'
    rw [self_sum, self_sum] at k'
    have e1 : ∑ a, normSq (zs (heap (Pi.single r 1 : Fin n → GaussianInt)) a) = normSq (zs (heap (Pi.single r 1)) r) :=
      Finset.sum_eq_single r (fun a _ ha => by rw [heap_num, Pi.single_eq_of_ne ha]; simp) (by simp)
    have e2 : normSq (zs (done (σ n) S (heap (Pi.single r 1))) r) = c * c * normSq (zs (heap (Pi.single r 1)) r) := by rw [Simple.done_is, row, normSq_mul, normSq_natCast]
    rw [e1, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), e2] at k'
    have z : ∑ a ∈ Finset.univ.erase r, normSq (zs (done (σ n) S (heap (Pi.single r 1))) a) = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => normSq_nonneg _).mp z t (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)
    rw [Simple.done_is] at this; exact normSq_eq_zero.mp this
  choose g hg using whole H
  have one : (fun t => if t = r then 2 * zs H t else 0) = zs H r • zs (heap (Pi.single r 1)) := by
    funext t; rw [Pi.smul_apply, heap_num]; by_cases h : t = r
    · subst h; simp; ring
    · simp [h]
  have both : (fun t => 2 * zs H t) = (fun t => if t = r then 2 * zs H t else 0) + fun t => if t = r then 0 else 2 * zs H t := by
    funext t; rw [Pi.add_apply]; split_ifs <;> simp
  have dbl : Ms (σ n) S *ᵥ (fun t => 2 * zs H t) = (2 : ℂ) • (Ms (σ n) S *ᵥ zs H) := by rw [← mulVec_smul]; rfl
  have atone : Ms (σ n) S *ᵥ (fun t => if t = r then 2 * zs H t else 0) = fun s => if s = r then 2 * (Ms (σ n) S *ᵥ zs H) s else 0 := by
    funext s; rw [one, mulVec_smul, Pi.smul_apply]
    by_cases h : s = r
    · subst h; rw [if_pos rfl, row, row, heap_num]; simp; ring
    · rw [if_neg h, col s h, smul_zero]
  cases b with
  | true =>
    have : (fun t => if decide (t = r) = true then 2 * zs H t else 0) = fun t => if t = r then 2 * zs H t else 0 := by funext t; simp
    rw [if_pos rfl, this, show Ms (σ n) (List.replicate c []) = (c : ℂ) • 1 by simp [Ms, Simple.M, Nat.cast_smul_eq_nsmul], smul_mulVec, one_mulVec, Pi.smul_apply]
    by_cases h : s = r
    · subst h; simp [row]; ring
    · simp [h]
  | false =>
    have : (fun t => if decide (t = r) = false then 2 * zs H t else 0) = fun t => if t = r then 0 else 2 * zs H t := by funext t; by_cases h : t = r <;> simp [h]
    rw [if_neg (by simp), this]
    have e := congrFun dbl s
    rw [both, mulVec_add, Pi.add_apply, atone, Pi.smul_apply, smul_eq_mul] at e
    by_cases h : s = r
    · subst h; simp only [if_true] at e; simp; linear_combination e
    · simp only [if_neg h, zero_add] at e; simp [h, e]

theorem keeps_again (c : ℕ) : KeepsTheTable (n := n) σ (List.replicate c []) c := fun E G => by
  have num : ∀ H, zs (done (σ n) (List.replicate c []) H) = (c : ℂ) • zs H := fun H => by
    rw [Simple.done_is, show Ms (σ n) (List.replicate c []) = (c : ℂ) • 1 by simp [Ms, Simple.M, Nat.cast_smul_eq_nsmul], smul_mulVec, one_mulVec]
  have : (cross2 (done (σ n) (List.replicate c []) E) (done (σ n) (List.replicate c []) G) : ℝ) = c * c * cross2 E G := by
    rw [cross_is, cross_is, num, num, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, star_def, conj_natCast, ← mul_assoc, show (c : ℂ) * c = ((c * c : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; ring
  exact_mod_cast this

theorem live_done (S : List (List (Step n (m n)))) (c : ℕ) (hc : 1 ≤ c) (hS : KeepsTheTable σ S c) (H : List (Bits n)) : self (done (σ n) S H) = 0 ↔ self H = 0 := by
  have k := hS H H
  rw [cross_self, cross_self] at k
  have c0 : (c : ℤ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : c ≠ 0)) (by exact_mod_cast (by omega : c ≠ 0))
  rw [k]; exact ⟨fun h => (mul_eq_zero.mp h).resolve_left c0, fun h => by rw [h, mul_zero]⟩

variable (w)

/-- "is it ring `r`?" is answered yes as often after runs that leave `r` alone as before them -/
theorem isIt_elsewhere (S : List (List (Step n (m n)))) (c : ℕ) (hc : 1 ≤ c) (hS : KeepsTheTable σ S c) (r : Fin n) (hr : Leaves σ S c r) (H : List (Bits n)) (live : self H ≠ 0) (live' : self (done (σ n) S H) ≠ 0) (b : Bool) :
    w.often (isIt (σ := σ) (done (σ n) S H) live' r) ⟨(), b⟩ = w.often (isIt (σ := σ) H live r) ⟨(), b⟩ := by
  classical
  let T0 := Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => Bool) (fun _ s => decide (s = r)) fun _ => [[]]
  let S' : T0.ι → List (List (Step n (m n))) := fun p => if p.2 = true then List.replicate c [] else S
  have kS : ∀ p, KeepsTheTable σ (S' p) c := fun p => by show KeepsTheTable σ (if p.2 = true then _ else _) c; split_ifs; exacts [keeps_again c, hS]
  -- ask first, and then do the runs with the answer "no", and as many times nothing with the answer "yes"
  let R : Asked σ (T0.next σ (fun _ => Unit) (fun _ _ => ()) S') := .next (isIt (σ := σ) H live r) (fun _ => Unit) (fun _ _ => ()) S' c hc kS
  let β : (Σ _ : T0.ι, Unit) ≃ (Σ _ : Unit, Bool) := ⟨fun p => p.1, fun p => ⟨p, ()⟩, fun _ => rfl, fun _ => rfl⟩
  have A : Alike (T0.next σ (fun _ => Unit) (fun _ _ => ()) S') (I1 σ (done (σ n) S H) r) β := by
    refine alike_of_num (T0.next σ (fun _ => Unit) (fun _ _ => ()) S') (I1 σ (done (σ n) S H) r) β id (fun _ _ h => h) 2 1 (by norm_num) le_rfl (fun p s => ?_) fun _ t h => absurd rfl (h t)
    · obtain ⟨⟨u, b⟩, x⟩ := p
      have e : zs ((T0.next σ (fun _ => Unit) (fun _ _ => ()) S').left ⟨⟨u, b⟩, x⟩) s = 2 * if decide (s = r) = b then 2 * (Ms (σ n) S *ᵥ zs H) s else 0 := by
        show zs (group (fun _ => ()) x (done (σ n) (if b = true then List.replicate c [] else S) (T0.left ⟨u, b⟩))) s = _
        rw [group_num, if_pos rfl, Simple.done_is, ← leaves_apart S c r hS hr H b s]
        exact congrArg (fun v => 2 * (Ms (σ n) (if b = true then List.replicate c [] else S) *ᵥ v) s) (funext fun t => isIt_left H r u b t)
      refine (congrArg (((2 : ℕ) : ℂ) * ·) (isIt_left (σ := σ) (done (σ n) S H) r u b s)).trans (Eq.trans ?_ (congrArg (((1 : ℕ) : ℂ) * ·) e).symm)
      rw [Simple.done_is]; simp
  have al : w.often R ⟨⟨(), b⟩, ()⟩ = w.often (isIt (σ := σ) (done (σ n) S H) live' r) ⟨(), b⟩ := w.often_alike R (isIt (σ := σ) (done (σ n) S H) live' r) β A ⟨⟨(), b⟩, ()⟩
  rw [← al]
  exact w.goes_on (isIt (σ := σ) H live r) (fun _ => Unit) (fun _ _ => ()) S' c hc kS ⟨(), b⟩ () fun k' hk => absurd rfl hk

/-- **The three rules follow.** In any world where trials are run, one answer comes each time, and how often each comes is a fact about the trial at that point, all three rules hold of "which ring?" -/
theorem the_last_three : HowOften σ w.ring where
  one n H live := by
    classical
    have a := w.often_one (which (σ := σ) H live)
    have e : ∀ r, w.ring n H r = w.often (which (σ := σ) H live) ⟨(), r⟩ := fun r => dif_pos live
    refine ⟨fun r => by rw [e]; exact a.1 _, ?_⟩
    simp only [e]; rw [← a.2]
    exact (sum_unit fun p => w.often (which (σ := σ) H live) p).symm
  elsewhere n S c H r hc hS hr := by
    classical
    by_cases live : self H = 0
    · rw [ring, ring, dif_neg (not_not.mpr live), dif_neg (not_not.mpr ((live_done S c hc hS H).mpr live))]
    · have live' : self (done (σ n) S H) ≠ 0 := fun h => live ((live_done S c hc hS H).mp h)
      rw [ring, ring, dif_pos live, dif_pos live']
      by_cases more : ∃ r', r ≠ r'
      · obtain ⟨r', h⟩ := more
        rw [w.which_or_isIt _ _ r r' h, w.which_or_isIt _ _ r r' h]
        exact w.isIt_elsewhere S c hc hS r hr H live live' true
      · -- one ring alone
        push Not at more
        have only : ∀ (K : List (Bits n)) (l : self K ≠ 0), w.often (which (σ := σ) K l) ⟨(), r⟩ = 1 := fun K l => by
          rw [← (w.often_one (which (σ := σ) K l)).2]
          refine ((sum_unit fun p => w.often (which (σ := σ) K l) p).trans ?_).symm
          exact Finset.sum_eq_single r (fun b _ hb => absurd (more b).symm hb) fun h => absurd (Finset.mem_univ r) h
        rw [only, only]
  room n i G H hG hi r := by
    classical
    have gn : ∀ s, zs G (i.succAbove s) = zs H s := fun s => by have := num_of_reads 1 _ _ (hG s) 0; rw [atRing_num, atRing_num] at this; simpa using this
    have g0 : zs G i = 0 := by have := num_of_reads 1 _ _ hi 0; rw [atRing_num] at this; simpa [zs] using this
    have same : (self G : ℝ) = self H := by rw [self_sum, self_sum, Fin.sum_univ_succAbove _ i, g0]; simp [gn]
    by_cases live : self H = 0
    · rw [ring, ring, dif_neg (not_not.mpr live), dif_neg (not_not.mpr (by rw [live] at same; exact_mod_cast same))]
    · have live' : self G ≠ 0 := fun h => live (by rw [h] at same; exact_mod_cast same.symm)
      rw [ring, ring, dif_pos live, dif_pos live']
      -- give one of the answers an empty fellow
      let T0 := Trial.next σ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => Fin n) (fun _ r => r) fun _ => [[]]
      let κ : T0.ι → Type := fun p => {b : Bool // b = true → p.2 = r}
      let γ : ∀ p, Fin n → κ p := fun p _ => ⟨false, by simp⟩
      let R : Asked σ (T0.next σ κ γ fun _ => [[]]) := .next (which (σ := σ) H live) κ γ (fun _ => [[]]) 1 le_rfl fun _ => keeps_one σ
      let f : (Σ p : T0.ι, κ p) → (Σ _ : Unit, Fin (n + 1)) := fun p => ⟨p.1.1, if p.2.1 = true then i else i.succAbove p.1.2⟩
      have inj : Function.Injective f := by
        rintro ⟨⟨u, t⟩, ⟨b, hb⟩⟩ ⟨⟨u', t'⟩, ⟨b', hb'⟩⟩ e
        have e2 : (if b = true then i else i.succAbove t) = if b' = true then i else i.succAbove t' := eq_of_heq (Sigma.mk.inj e).2
        cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at e2
        · obtain rfl := Fin.succAbove_right_injective e2; rfl
        · exact absurd e2 (Fin.succAbove_ne i t)
        · exact absurd e2.symm (Fin.succAbove_ne i t')
        · obtain rfl : t = r := hb rfl; obtain rfl : t' = _ := hb' rfl; rfl
      have sur : Function.Surjective f := by
        rintro ⟨u, x⟩
        by_cases hx : x = i
        · exact ⟨⟨⟨u, r⟩, ⟨true, fun _ => rfl⟩⟩, by simp [f, hx]⟩
        · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hx
          exact ⟨⟨⟨u, t⟩, ⟨false, by simp⟩⟩, by simp [f]⟩
      let β := Equiv.ofBijective f ⟨inj, sur⟩
      have num : ∀ (p : T0.ι) (k : κ p) s, zs ((T0.next σ κ γ fun _ => [[]]).left ⟨p, k⟩) s = if k.1 = false then 2 * (if s = p.2 then 2 * zs H s else 0) else 0 := fun p k s => by
        show zs (group (γ p) k (done (σ n) [[]] (T0.left p))) s = _
        have q : γ p s = k ↔ k.1 = false := ⟨fun h => by rw [← h], fun h => Subtype.ext h.symm⟩
        rw [group_num, done_one, show zs (T0.left p) s = _ from which_left H p.1 p.2 s]; simp only [q]
      have A : Alike (T0.next σ κ γ fun _ => [[]]) (W1 σ G) β := by
        refine alike_of_num (T0.next σ κ γ fun _ => [[]]) (W1 σ G) β i.succAbove Fin.succAbove_right_injective 2 1 (by norm_num) le_rfl (fun p s => ?_) fun p t h => ?_
        · obtain ⟨⟨u, t⟩, ⟨b, hb⟩⟩ := p
          change ((2 : ℕ) : ℂ) * zs ((W1 σ G).left ⟨u, if b = true then i else i.succAbove t⟩) (i.succAbove s) = ((1 : ℕ) : ℂ) * zs ((T0.next σ κ γ fun _ => [[]]).left ⟨⟨u, t⟩, ⟨b, hb⟩⟩) s
          refine (congrArg (((2 : ℕ) : ℂ) * ·) (which_left (σ := σ) G u _ (i.succAbove s))).trans (Eq.trans ?_ (congrArg (((1 : ℕ) : ℂ) * ·) (num ⟨u, t⟩ ⟨b, hb⟩ s)).symm)
          cases b
          · simp [gn, Fin.succAbove_right_injective.eq_iff]
          · simp [Fin.succAbove_ne]
        · have ti : t = i := by by_contra hx; obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hx; exact h s rfl
          subst ti
          change zs ((W1 σ G).left ⟨(β p).1, (β p).2⟩) t = 0
          rw [which_left, g0]; simp
      have al : w.often R ⟨⟨(), r⟩, ⟨false, by simp⟩⟩ = w.often (which (σ := σ) G live') ⟨(), i.succAbove r⟩ := w.often_alike R (which (σ := σ) G live') β A ⟨⟨(), r⟩, ⟨false, by simp⟩⟩
      rw [← al]
      refine w.goes_on (which (σ := σ) H live) κ γ (fun _ => [[]]) 1 le_rfl (fun _ => keeps_one σ) ⟨(), r⟩ ⟨false, by simp⟩ fun k' hk s => ?_
      exact (num ⟨(), r⟩ k' s).trans (if_neg fun h => hk (Subtype.ext h))

/-- **So each ring is the answer as often as its share.** -/
theorem as_often_as_its_share (hσ : ∀ n, Joined (σ n)) (H : List (Bits n)) (live : self H ≠ 0) (r : Fin n) : RateOf (fun j => (w.comes (which (σ := σ) H live) j).2) r (self (atRing r H) / self H) := by
  classical
  have a := what_it_has_to_be σ hσ w.ring w.the_last_three H live r
  rw [ring, dif_pos live] at a
  rw [← a]
  have b := w.often_is (which (σ := σ) H live) ⟨(), r⟩
  unfold RateOf at b ⊢
  refine b.congr fun M => ?_
  congr 3; ext j
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  exact ⟨fun h => by rw [h], fun h => Sigma.ext rfl (heq_of_eq h)⟩

end World
end Minimal
#print axioms Minimal.World.often_stays
#print axioms Minimal.World.nothing_comes
#print axioms Minimal.World.the_last_three
#print axioms Minimal.World.as_often_as_its_share
