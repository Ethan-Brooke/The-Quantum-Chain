/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import RecordStays

/-!
# The squares from the absence of traces

How often a system is found at each of its places, if the run leaves no trace. The conditions are the four of `NoTrace`: whole moments may change places; a round more at a place that has a moment goes unnoticed; the system is found at just one place, never at one that had no moment, unless everything cancels; and what is done among the other places, if nothing is lost, doesn't change how often it's found at this one.

*Results.*
* The squares follow, on four places or more (`the_squares`).
* Two that cancel leave nothing (`two_ways_that_cancel`, `only_the_sums`).
* Two of the rules of `RecordStays` follow as well: two questions in either order (`either_order`), and two mirrors side by side (`the_two_mirrors`).
* The squares keep every rule (`the_squares_keep_them`). To count every moment for one, as with balls, keeps all but the round (`balls_keep_all_but_the_round`).

The conditions are assumptions about a run. They are no theorem of what a device may keep: in `AKeeperOfTheSums` a device with no trace of the order or of a round finds by any rule that goes by the sums.

*Reference.* That what is done elsewhere changes nothing here is the principle of W. H. Zurek, *Probabilities from entanglement, Born's rule from envariance*, Phys. Rev. A 71 (2005) 052105. There it is said of two entangled systems, and here of the places of one.

*Words.* An *occupant* is a system, and its *places*, also called *strips*, are its basis states. A *run* gives each place a list of *moments*, each of them one of the four states of the elementary unit. What a place *comes to* is the sum of its moments as complex numbers, which is its amplitude up to a common factor. A *round* is a full cycle of four steps. A run is *raw* if no record is made in it and nothing keeps a trace of it.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)
variable {n : ℕ}

/-! ## 1. Whole numbers -/

abbrev G := GaussianInt
/-- the square of the length -/
def sq (z : G) : ℤ := z.re * z.re + z.im * z.im
theorem sq_nonneg' (z : G) : 0 ≤ sq z := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
theorem sq_zero : sq 0 = 0 := rfl
theorem sq_one : sq 1 = 1 := rfl
theorem four_squares (m : ℕ) : ∃ α β : G, sq α + sq β = m := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares m
  refine ⟨⟨a, b⟩, ⟨c, d⟩, ?_⟩; simp only [sq]; rw [← h]; push_cast; ring

/-- **every whole number from two on is two squares and two squares, and neither two are nothing** -/
theorem in_two_parts (N : ℕ) (hN : 2 ≤ N) : ∃ α β : G, 0 < sq α ∧ 0 < sq β ∧ sq α + sq β = N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have alone : ∀ a : ℕ, a * a = N → ∃ α β : G, 0 < sq α ∧ 0 < sq β ∧ sq α + sq β = N := fun a ha => by
      have a2 : 2 ≤ a := by
        by_contra h; interval_cases a <;> omega
      have aN : a < N := by nlinarith
      obtain ⟨α, β, pα, pβ, e⟩ := ih a aN a2
      have eN : (sq α + sq β) * (sq α + sq β) = N := by rw [e, ← ha]; push_cast; ring
      by_cases same : sq α = sq β
      · refine ⟨⟨sq α, sq α⟩, ⟨sq α, sq α⟩, ?_, ?_, ?_⟩ <;> simp only [sq] at * <;> nlinarith
      · refine ⟨⟨sq α - sq β, 0⟩, ⟨2 * (α.re * β.re - α.im * β.im), 2 * (α.re * β.im + α.im * β.re)⟩, ?_, ?_, ?_⟩
        · have := mul_self_pos.2 (sub_ne_zero.2 same)
          show 0 < (sq α - sq β) * (sq α - sq β) + 0 * 0; linarith
        · have : sq (⟨2 * (α.re * β.re - α.im * β.im), 2 * (α.re * β.im + α.im * β.re)⟩ : G) = 4 * (sq α * sq β) := by simp only [sq]; ring
          rw [this]; positivity
        · rw [← eN]; simp only [sq]; ring
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares N
    have sum : ∀ p q r s : ℕ, p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = N → (0 < p ∨ 0 < q) → (0 < r ∨ 0 < s) → ∃ α β : G, 0 < sq α ∧ 0 < sq β ∧ sq α + sq β = N := fun p q r s e h1 h2 => by
      refine ⟨⟨p, q⟩, ⟨r, s⟩, ?_, ?_, ?_⟩
      · simp only [sq]; rcases h1 with h | h <;> positivity
      · simp only [sq]; rcases h2 with h | h <;> positivity
      · simp only [sq]; rw [← e]; push_cast; ring
    rcases Nat.eq_zero_or_pos a with a0 | a0 <;> rcases Nat.eq_zero_or_pos b with b0 | b0 <;> rcases Nat.eq_zero_or_pos c with c0 | c0 <;> rcases Nat.eq_zero_or_pos d with d0 | d0
    · subst a0 b0 c0 d0; omega
    · exact alone d (by rw [← h, a0, b0, c0]; ring)
    · exact alone c (by rw [← h, a0, b0, d0]; ring)
    · exact sum c a d b (by rw [← h]; ring) (.inl c0) (.inl d0)
    · exact alone b (by rw [← h, a0, c0, d0]; ring)
    · exact sum b a d c (by rw [← h]; ring) (.inl b0) (.inl d0)
    · exact sum b a c d (by rw [← h]; ring) (.inl b0) (.inl c0)
    · exact sum b a c d (by rw [← h]; ring) (.inl b0) (.inl c0)
    · exact alone a (by rw [← h, b0, c0, d0]; ring)
    · exact sum a b d c (by rw [← h]; ring) (.inl a0) (.inl d0)
    · exact sum a b c d h (.inl a0) (.inl c0)
    · exact sum a b c d h (.inl a0) (.inl c0)
    · exact sum a c b d (by rw [← h]; ring) (.inl a0) (.inl b0)
    · exact sum a c b d (by rw [← h]; ring) (.inl a0) (.inl b0)
    · exact sum a d b c (by rw [← h]; ring) (.inl a0) (.inl b0)
    · exact sum a b c d h (.inl a0) (.inl c0)

/-- four strips with something, the rest with nothing -/
def on4 (a b c d : Fin n) (α β γ δ : G) : Fin n → G := fun s => if s = a then α else if s = b then β else if s = c then γ else if s = d then δ else 0
theorem sum_on4 {M : Type*} [AddCommMonoid M] {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (f : Fin n → G → M) (f0 : ∀ s, f s 0 = 0) (α β γ δ : G) : ∑ s, f s (on4 a b c d α β γ δ s) = f a α + f b β + f c γ + f d δ := by
  have : ∑ s, f s (on4 a b c d α β γ δ s) = ∑ s ∈ ({a, b, c, d} : Finset (Fin n)), f s (on4 a b c d α β γ δ s) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun s _ h => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simp [on4, h.1, h.2.1, h.2.2.1, h.2.2.2, f0]
  rw [this, Finset.sum_insert (by simp [ab, ac, ad]), Finset.sum_insert (by simp [bc, bd]), Finset.sum_insert (by simp [cd]), Finset.sum_singleton]
  simp [on4, ab.symm, ac.symm, ad.symm, bc.symm, bd.symm, cd.symm, add_assoc]

theorem two_more (four : 4 ≤ n) (a b : Fin n) : ∃ c d : Fin n, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h : 1 < (({a, b} : Finset (Fin n))ᶜ).card := by
    have := Finset.card_le_two (a := a) (b := b); rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨c, hc, d, hd, cd⟩ := Finset.one_lt_card.1 h
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  exact ⟨c, d, Ne.symm hc.1, Ne.symm hd.1, Ne.symm hc.2, Ne.symm hd.2, cd⟩
theorem one_more (three : 3 ≤ n) (a b : Fin n) : ∃ c : Fin n, a ≠ c ∧ b ≠ c := by
  have h : 0 < (({a, b} : Finset (Fin n))ᶜ).card := by
    have := Finset.card_le_two (a := a) (b := b); rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.1 h
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact ⟨c, Ne.symm hc.1, Ne.symm hc.2⟩

/-- **if each strip's share goes by its own number and the whole, and they always make one, they are the squares** -/
theorem it_must_be_the_square (four : 4 ≤ n) (h : Fin n → G → ℝ) {T : ℕ} (T0 : 0 < T) (h0 : ∀ s, h s 0 = 0)
    (h1 : ∀ z : Fin n → G, ∑ s, sq (z s) = T → ∑ s, h s (z s) = 1) (a : Fin n) (α : G) (hα : sq α ≤ T) : h a α = sq α / T := by
  obtain ⟨b, _, ab, _, _, _, _⟩ := two_more four a a
  obtain ⟨c, d, ac, ad, bc, bd, cd⟩ := two_more four a b
  have rest : ∀ N : ℕ, N ≤ T → ∃ r : ℝ, ∀ α β : G, sq α + sq β = N → h a α + h b β = r := fun N hN => by
    obtain ⟨γ, δ, e⟩ := four_squares (T - N)
    refine ⟨1 - h c γ - h d δ, fun α β hab => ?_⟩
    have := h1 (on4 a b c d α β γ δ) (by rw [sum_on4 ab ac ad bc bd cd (fun _ => sq) (fun _ => rfl)]; push_cast [hN] at e; linarith)
    rw [sum_on4 ab ac ad bc bd cd h h0] at this; linarith
  have key : ∀ N : ℕ, N ≤ T → ∀ α β : G, sq α + sq β = N → h a α + h b β = N * h a 1 := fun N => by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN α β e
      obtain ⟨r, hr⟩ := rest N hN
      rcases Nat.lt_or_ge N 2 with lt | ge
      · interval_cases N
        · have := hr 0 0 (by simp [sq_zero]); rw [hr α β e, ← this, h0, h0]; simp
        · have := hr 1 0 (by simp [sq_zero, sq_one]); rw [hr α β e, ← this, h0]; simp
      · obtain ⟨α', β', pα, pβ, e'⟩ := in_two_parts N ge
        have x := ih (sq α').toNat (by omega) (by omega) α' 0 (by rw [sq_zero]; omega)
        have y := ih (sq β').toNat (by omega) (by omega) 0 β' (by rw [sq_zero]; omega)
        rw [h0, add_zero] at x; rw [h0, zero_add] at y
        rw [hr α β e, ← hr α' β' e', x, y, ← add_mul]; congr 1
        have : ((sq α').toNat : ℤ) + (sq β').toNat = N := by omega
        exact_mod_cast this
  have unit : (T : ℝ) * h a 1 = 1 := by
    obtain ⟨α', β', e⟩ := four_squares T
    rw [← key T le_rfl α' β' e]
    have := h1 (on4 a b c d α' β' 0 0) (by rw [sum_on4 ab ac ad bc bd cd (fun _ => sq) (fun _ => rfl), sq_zero, e]; simp)
    rw [sum_on4 ab ac ad bc bd cd h h0, h0, h0] at this; linarith
  have t0 : (T : ℝ) ≠ 0 := by positivity
  have k := key (sq α).toNat (by have := sq_nonneg' α; omega) α 0 (by have := sq_nonneg' α; rw [sq_zero]; omega)
  rw [h0, add_zero] at k
  have c' : (((sq α).toNat : ℕ) : ℝ) = (sq α : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (sq_nonneg' α)
  rw [k, c', eq_div_iff t0]; linear_combination (sq α : ℝ) * unit

/-! ## 2. What can be done to the strips -/

/-- one thing done to all the strips: strip `s` takes over what `src s` had, and that makes `steps s` steps -/
structure Doing (n : ℕ) where
  src : Equiv.Perm (Fin n)
  steps : Fin n → ℕ
/-- the same thing backwards -/
def Doing.back (P : Doing n) : Doing n := ⟨P.src.symm, fun s => 3 * P.steps (P.src.symm s)⟩
/-- some such things, all of them ways the one run goes: each strip has the moments of every way -/
def allOf (F : List (Doing n)) (x : Runs n) : Runs n := fun s => F.flatMap fun P => (x (P.src s)).map (turn^[P.steps s])
/-- **nothing is lost:** there and back again, each strip has just what it had, `N` times over -/
def NothingLost (F : List (Doing n)) : Prop := ∃ N : ℕ, 0 < N ∧ ∀ x s, comesTo (allOf (F.map Doing.back) (allOf F x) s) = N * comesTo (x s)
/-- `c` is left to itself: it makes steps of its own and takes over from no other -/
def LeftAlone (F : List (Doing n)) (c : Fin n) : Prop := ∀ P ∈ F, P.src c = c

/-- **the rules.** `q x o` is how often, of all the times, strip `o` is found after the raw run `x` -/
structure NoTrace (q : Runs n → Fin n → ℝ) : Prop where
  /-- whole moments may change places -/
  order : ∀ x y, (∀ s, (x s).Perm (y s)) → q x = q y
  /-- a round more at a strip that is there goes unnoticed -/
  round : ∀ x s, x s ≠ [] → q (Function.update x s (x s ++ cycle)) = q x
  /-- a strip without a moment isn't found -/
  nothing : ∀ x s, x s = [] → q x s = 0
  /-- unless everything cancels, it's found, and at just one strip -/
  one : ∀ x s, comesTo (x s) ≠ 0 → ∑ o, q x o = 1
  /-- **what is done among the other strips doesn't change how often it's found at this one** -/
  elsewhere : ∀ F c, NothingLost F → LeftAlone F c → ∀ x, q (allOf F x) c = q x c

/-- what a list of doings makes of the sums -/
noncomputable def sums (F : List (Doing n)) (z : Fin n → ℂ) : Fin n → ℂ := fun s => (F.map fun P => I ^ P.steps s * z (P.src s)).sum
theorem comesTo_steps (k : ℕ) (l : List (Bool × Bool)) : comesTo (l.map turn^[k]) = I ^ k * comesTo l := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : l.map turn^[k + 1] = (l.map turn^[k]).map turn := by rw [List.map_map]; congr 1; funext m; exact Function.iterate_succ_apply' _ _ _
    rw [this, comesTo_turned, ih]; ring
theorem comesTo_allOf (F : List (Doing n)) (x : Runs n) (s : Fin n) : comesTo (allOf F x s) = sums F (fun s => comesTo (x s)) s := by
  induction F with
  | nil => simp [allOf, sums, comesTo]
  | cons P F ih =>
    simp only [allOf, sums, List.flatMap_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [comesTo_two, ih, comesTo_steps]
theorem nothing_lost {F : List (Doing n)} {N : ℕ} (N0 : 0 < N) (h : ∀ z, sums (F.map Doing.back) (sums F z) = fun s => N * z s) : NothingLost F :=
  ⟨N, N0, fun x s => by rw [comesTo_allOf, (funext (comesTo_allOf F x) : (fun s => comesTo (allOf F x s)) = _), h]⟩
theorem allOf_there {F : List (Doing n)} {P : Doing n} (hP : P ∈ F) {x : Runs n} {s : Fin n} (h : x (P.src s) ≠ []) : allOf F x s ≠ [] := by
  intro e; simp only [allOf, List.flatMap_eq_nil_iff, List.map_eq_nil_iff] at e; exact h (e P hP)
theorem one_back (s : Fin n) : (Equiv.symm (1 : Equiv.Perm (Fin n))) s = s := rfl
theorem four_steps (k : ℕ) : I ^ (3 * k) * I ^ k = 1 := by rw [← pow_add, show 3 * k + k = 4 * k by ring, pow_mul, I_pow_four, one_pow]
theorem I_six : I ^ 6 = -1 := by rw [show 6 = 4 + 2 by rfl, pow_add, I_pow_four, I_sq]; ring

/-! ## 3. Two that cancel leave nothing -/
namespace NoTrace
variable {q : Runs n → Fin n → ℝ} (h : NoTrace q)
include h

/-- the run, and beside it the run one step on -/
theorem beside_itself (x : Runs n) : q (fun s => x s ++ (x s).map turn) = q x := by
  funext c
  have := h.elsewhere [⟨1, fun _ => 0⟩, ⟨1, fun _ => 1⟩] c (nothing_lost (N := 2) (by norm_num) fun z => by
    funext s; simp [sums, Doing.back, I_pow_three, one_back]; linear_combination (-z s) * I_mul_I) (by intro P hP; simp at hP; rcases hP with rfl | rfl <;> rfl) x
  rw [← this]; congr 1; funext s; simp [allOf]

theorem rounds_at (x : Runs n) (s : Fin n) (hs : x s ≠ []) (k : ℕ) : q (Function.update x s (x s ++ (List.replicate k cycle).flatten)) = q x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← h.round (Function.update x s (x s ++ (List.replicate k cycle).flatten)) s (by simp [hs])]
    congr 1; funext t; by_cases ts : t = s
    · subst ts; simp [List.replicate_succ']
    · simp [ts]
theorem rounds_anywhere (x : Runs n) (k : Fin n → ℕ) (hk : ∀ s, x s = [] → k s = 0) (A : Finset (Fin n)) :
    q (fun s => if s ∈ A then x s ++ (List.replicate (k s) cycle).flatten else x s) = q x := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A aA ih =>
    by_cases xa : x a = []
    · rw [← ih]; congr 1; funext s; by_cases sa : s = a
      · subst sa; simp [aA, hk s xa]
      · simp [sa]
    · rw [← ih, ← h.rounds_at (fun s => if s ∈ A then x s ++ (List.replicate (k s) cycle).flatten else x s) a (by simp [aA, xa]) (k a)]
      congr 1; funext s; by_cases sa : s = a
      · subst sa; simp [aA]
      · simp [sa]
end NoTrace

theorem by_counts (l : List (Bool × Bool)) : comesTo l = (1 + I) * ((((l.count (true, true) : ℤ) - l.count (false, false) : ℤ) : ℂ) + (((l.count (false, true) : ℤ) - l.count (true, false) : ℤ) : ℂ) * I) := by
  induction l with
  | nil => simp [comesTo]
  | cons m l ih =>
    have c : comesTo (m :: l) = val m + comesTo l := by simp [comesTo]
    obtain ⟨p, r⟩ := m
    rw [c, ih]; cases p <;> cases r <;> simp [val] <;> ring_nf <;> simp [I_sq] <;> ring
theorem count_turned (l : List (Bool × Bool)) (m : Bool × Bool) : (l.map turn).count (turn m) = l.count m :=
  List.count_map_of_injective l turn (fun a b e => by revert a b; decide) m
theorem count_rounds (k : ℕ) (m : Bool × Bool) : (List.replicate k cycle).flatten.count m = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih]
    have : ∀ m, cycle.count m = 1 := by decide
    have := this m
    omega
/-- two lists with one sum: put each beside itself one step on, and they differ by whole rounds -/
theorem they_differ_by_rounds {l r : List (Bool × Bool)} (e : comesTo l = comesTo r) :
    ∃ j k : ℕ, ((l ++ l.map turn) ++ (List.replicate j cycle).flatten).Perm ((r ++ r.map turn) ++ (List.replicate k cycle).flatten) := by
  rw [by_counts, by_counts r] at e
  obtain ⟨e1, e2⟩ := one_way_only e
  refine ⟨((r.count (true, true) : ℤ) - l.count (true, true) + (r.count (false, true) - l.count (false, true))).toNat,
    (-((r.count (true, true) : ℤ) - l.count (true, true) + (r.count (false, true) - l.count (false, true)))).toNat, ?_⟩
  rw [List.perm_iff_count]
  intro m
  have a := fun l => count_turned l (true, true); have b := fun l => count_turned l (false, true)
  have c := fun l => count_turned l (false, false); have d := fun l => count_turned l (true, false)
  simp only [turn, Bool.not_true, Bool.not_false] at a b c d
  simp only [List.count_append, count_rounds]
  obtain ⟨p, s⟩ := m
  cases p <;> cases s <;> simp only [a, b, c, d] <;> omega

namespace NoTrace
variable {q : Runs n → Fin n → ℝ} (h : NoTrace q)
include h

/-- **it goes by the sums only,** as long as the same strips had a moment -/
theorem only_the_sums {x y : Runs n} (e : ∀ s, comesTo (x s) = comesTo (y s)) (there : ∀ s, x s = [] ↔ y s = []) : q x = q y := by
  choose j k hjk using fun s => they_differ_by_rounds (e s)
  have hx := h.rounds_anywhere (fun s => x s ++ (x s).map turn) (fun s => if x s = [] then 0 else j s) (fun s hs => by simp at hs; simp [hs]) Finset.univ
  have hy := h.rounds_anywhere (fun s => y s ++ (y s).map turn) (fun s => if y s = [] then 0 else k s) (fun s hs => by simp at hs; simp [hs]) Finset.univ
  rw [← h.beside_itself x, ← h.beside_itself y, ← hx, ← hy]
  refine h.order _ _ fun s => ?_
  simp only [Finset.mem_univ, if_true]
  by_cases xs : x s = []
  · rw [if_pos xs, if_pos ((there s).1 xs), xs, (there s).1 xs]
  · rw [if_neg xs, if_neg fun ys => xs ((there s).2 ys)]; exact hjk s

/-- **two ways that cancel.** Whatever strip `a` had, strip `b` has it too, by two ways that cancel; `c` doesn't notice -/
theorem two_ways_that_cancel (x : Runs n) {a b c : Fin n} (ac : a ≠ c) (bc : b ≠ c) :
    ∃ y : Runs n, (∀ s, comesTo (y s) = comesTo (x s)) ∧ (∀ s, x s ≠ [] → y s ≠ []) ∧ (x a ≠ [] → y b ≠ []) ∧ q y c = q x c := by
  have A : ∀ z, sums [⟨1, fun _ => 0⟩, ⟨Equiv.swap a b, fun _ => 0⟩, ⟨Equiv.swap a b, fun _ => 2⟩] z = z := fun z => by funext s; simp [sums]
  refine ⟨allOf [⟨1, fun _ => 0⟩, ⟨Equiv.swap a b, fun _ => 0⟩, ⟨Equiv.swap a b, fun _ => 2⟩] x, fun s => ?_, fun s hs => ?_, fun ha => ?_, ?_⟩
  · rw [comesTo_allOf, A]
  · exact allOf_there (P := ⟨1, fun _ => 0⟩) (by simp) hs
  · exact allOf_there (P := ⟨Equiv.swap a b, fun _ => 0⟩) (by simp) (by simpa using ha)
  · refine h.elsewhere _ c (nothing_lost (N := 1) one_pos fun z => ?_) ?_ x
    · rw [A]; funext s; simp [sums, Doing.back, I_six, one_back]
    · intro P hP; simp at hP; rcases hP with rfl | rfl | rfl
      · rfl
      · exact Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm
      · exact Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm
end NoTrace

/-! ## 4. Whatever loses nothing can be done -/

/-- some steps that come to a given whole number -/
def ks (w : G) : List ℕ := List.replicate w.re.toNat 0 ++ List.replicate (-w.re).toNat 2 ++ List.replicate w.im.toNat 1 ++ List.replicate (-w.im).toNat 3
/-- a whole number of steps, as a number of the plane -/
noncomputable def num (w : G) : ℂ := w.re + w.im * I
theorem parts (a : ℤ) : ((a.toNat : ℕ) : ℂ) - ((-a).toNat : ℕ) = a := by
  have : ((a.toNat : ℕ) : ℤ) - ((-a).toNat : ℕ) = a := by omega
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
theorem ks_sum (w : G) (y : ℂ) : ((ks w).map fun k => I ^ k * y).sum = num w * y := by
  simp only [ks, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul, num, pow_zero, pow_one, I_sq, I_pow_three]
  rw [← parts w.re, ← parts w.im]; ring
theorem ks_back (w : G) (y : ℂ) : ((ks w).map fun k => I ^ (3 * k) * y).sum = num (star w) * y := by
  have nine : I ^ 9 = I := by rw [show 9 = 4 + 4 + 1 by rfl, pow_add, pow_add, I_pow_four]; ring
  simp only [ks, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, nsmul_eq_mul, num, mul_zero, pow_zero, mul_one, I_pow_three, Nat.reduceMul, I_six, nine]
  have a := parts w.re; have b := parts w.im
  simp only [Zsqrtd.re_star, Zsqrtd.im_star]; push_cast; rw [← a, ← b]; ring
theorem num_mul (v w : G) : num (v * w) = num v * num w := by
  simp only [num, Zsqrtd.re_mul, Zsqrtd.im_mul]; push_cast; linear_combination (-(v.im : ℂ) * w.im) * I_mul_I
theorem num_add (v w : G) : num (v + w) = num v + num w := by simp only [num, Zsqrtd.re_add, Zsqrtd.im_add]; push_cast; ring
theorem num_zero : num 0 = 0 := by simp [num]
theorem num_sum {ι : Type*} (S : Finset ι) (f : ι → G) : num (∑ i ∈ S, f i) = ∑ i ∈ S, num (f i) := by
  induction S using Finset.cons_induction with
  | empty => simp [num_zero]
  | cons a S h ih => rw [Finset.sum_cons, Finset.sum_cons, num_add, ih]
theorem num_nat (N : ℕ) : num (N : G) = N := by simp [num]
theorem normSq_num (w : G) : normSq (num w) = sq w := by simp [num, normSq_apply, sq]

/-- strip `s` takes over from `t`, `k` steps on, twice; and everything else cancels -/
def hand (s t : Fin n) (k : ℕ) : List (Doing n) := [⟨Equiv.swap s t, fun u => if u = s then k else 0⟩, ⟨Equiv.swap s t, fun u => if u = s then k else 2⟩]
theorem hand_does (s t : Fin n) (k : ℕ) (z : Fin n → ℂ) (u : Fin n) : sums (hand s t k) z u = if s = u then 2 * (I ^ k * z t) else 0 := by
  by_cases us : u = s
  · subst us; simp [sums, hand]; ring
  · simp [sums, hand, us, Ne.symm us]
theorem hand_back (s t : Fin n) (k : ℕ) (z : Fin n → ℂ) (u : Fin n) : sums ((hand s t k).map Doing.back) z u = if t = u then 2 * (I ^ (3 * k) * z s) else 0 := by
  by_cases ut : u = t
  · subst ut; simp [sums, hand, Doing.back]; ring
  · have : Equiv.swap s t u ≠ s := fun h => ut ((Equiv.swap s t).injective (h.trans (Equiv.swap_apply_right s t).symm))
    simp [sums, hand, Doing.back, this, Ne.symm ut, I_six]
theorem sums_flatMap {ι : Type*} (L : List ι) (f : ι → List (Doing n)) (z : Fin n → ℂ) (u : Fin n) : sums (L.flatMap f) z u = (L.map fun a => sums (f a) z u).sum := by
  induction L with
  | nil => simp [sums]
  | cons a L ih => simp only [sums, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]

/-- **any pattern of whole numbers,** taken twice, is a list of things that can be done -/
def pattern (K : Fin n → Fin n → G) : List (Doing n) := (List.finRange n).flatMap fun s => (List.finRange n).flatMap fun t => (ks (K s t)).flatMap fun k => hand s t k
theorem pattern_does (K : Fin n → Fin n → G) (z : Fin n → ℂ) (u : Fin n) : sums (pattern K) z u = 2 * ∑ t, num (K u t) * z t := by
  have one : ∀ s t, ((ks (K s t)).map fun k => sums (hand s t k) z u).sum = if s = u then 2 * (num (K s t) * z t) else 0 := fun s t => by
    simp only [hand_does]; split_ifs
    · rw [List.sum_map_mul_left, ks_sum]
    · simp
  simp only [pattern, sums_flatMap, one, ← Fin.sum_univ_def]
  rw [Finset.sum_comm]; simp [Finset.mul_sum]
theorem pattern_back (K : Fin n → Fin n → G) (z : Fin n → ℂ) (u : Fin n) : sums ((pattern K).map Doing.back) z u = 2 * ∑ s, num (star (K s u)) * z s := by
  have one : ∀ s t, ((ks (K s t)).map fun k => sums ((hand s t k).map Doing.back) z u).sum = if t = u then 2 * (num (star (K s t)) * z s) else 0 := fun s t => by
    simp only [hand_back]; split_ifs
    · rw [List.sum_map_mul_left, ks_back]
    · simp
  simp only [pattern, List.map_flatMap, sums_flatMap, one, ← Fin.sum_univ_def]
  simp [Finset.mul_sum]
theorem pattern_loses_nothing {K : Fin n → Fin n → G} {N : ℕ} (N0 : 0 < N) (hK : ∀ a b, ∑ s, star (K s a) * K s b = if a = b then (N : G) else 0) : NothingLost (pattern K) := by
  refine nothing_lost (N := 4 * N) (by omega) fun z => funext fun u => ?_
  rw [pattern_back]; simp only [pattern_does]
  have : ∀ t, ∑ s, num (star (K s u)) * num (K s t) = if u = t then (N : ℂ) else 0 := fun t => by
    simp only [← num_mul]; rw [← num_sum, hK]; split_ifs <;> simp [num_nat, num_zero]
  calc 2 * ∑ s, num (star (K s u)) * (2 * ∑ t, num (K s t) * z t) = 4 * ∑ t, (∑ s, num (star (K s u)) * num (K s t)) * z t := by
        simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [this, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; push_cast; ring
theorem pattern_leaves {K : Fin n → Fin n → G} {c : Fin n} (h : ∀ s, s ≠ c → K s c = 0 ∧ K c s = 0) : LeftAlone (pattern K) c := by
  intro P hP
  simp only [pattern, List.mem_flatMap, List.mem_finRange, true_and] at hP
  obtain ⟨s, t, k, hk, hP⟩ := hP
  have K0 : K s t ≠ 0 := fun e => by rw [e] at hk; simp [ks] at hk
  have src : P.src = Equiv.swap s t := by simp only [hand, List.mem_cons, List.not_mem_nil, or_false] at hP; rcases hP with rfl | rfl <;> rfl
  rw [src]
  by_cases sc : s = c
  · by_cases tc : t = c
    · subst sc; subst tc; simp
    · exact absurd (sc ▸ (h t tc).2) K0
  · by_cases tc : t = c
    · exact absurd (tc ▸ (h s sc).1) K0
    · exact Equiv.swap_apply_of_ne_of_ne (Ne.symm sc) (Ne.symm tc)

/-! ## 5. The squares -/

/-- a run in which every strip had a moment, with given sums -/
noncomputable def full (z : Fin n → G) : Runs n := fun s => Classical.choose (had_by_a_run (z s).re (z s).im) ++ cycle
theorem comesTo_full (z : Fin n → G) (s : Fin n) : comesTo (full z s) = (1 + I) * num (z s) := by
  rw [full, comesTo_two, comesTo_cycle, add_zero, Classical.choose_spec (had_by_a_run (z s).re (z s).im)]; rfl
theorem full_there (z : Fin n → G) (s : Fin n) : full z s ≠ [] := by simp [full, cycle]
theorem one_I : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
theorem num_inj {v w : G} (h : num v = num w) : v = w := by
  have := one_way_only (congrArg (fun t => (1 + I) * t) h); exact Zsqrtd.ext this.1 this.2

namespace NoTrace
variable {q : Runs n → Fin n → ℝ} (h : NoTrace q)
include h

theorem pattern_unnoticed {K : Fin n → Fin n → G} {N : ℕ} (N0 : 0 < N) (hK : ∀ a b, ∑ s, star (K s a) * K s b = if a = b then (N : G) else 0) {c : Fin n}
    (hc : ∀ s, s ≠ c → K s c = 0 ∧ K c s = 0) {z w : Fin n → G} (e : ∀ s, 2 * ∑ t, K s t * z t = w s) : q (full w) c = q (full z) c := by
  have lost := pattern_loses_nothing N0 hK
  rw [← h.elsewhere _ c lost (pattern_leaves hc) (full z)]
  refine congrFun (h.only_the_sums (fun s => ?_) fun s => ?_) c
  · rw [comesTo_allOf, pattern_does, comesTo_full, ← e s, two_mul, num_add, num_sum]
    simp only [comesTo_full, num_mul]
    rw [← two_mul, ← mul_assoc, mul_comm (1 + I) 2, mul_assoc, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  · refine iff_of_false (full_there w s) ?_
    obtain ⟨P, hP⟩ : ∃ P, P ∈ pattern K := by
      by_contra no
      have nil : pattern K = [] := List.eq_nil_iff_forall_not_mem.2 fun P hP => no ⟨P, hP⟩
      obtain ⟨M, M0, hM⟩ := lost
      have := hM (full fun _ => 1) s
      rw [nil, comesTo_full] at this
      have num1 : num 1 = 1 := by simp [num]
      rw [num1] at this; simp only [allOf, List.map_nil, List.flatMap_nil, comesTo, List.sum_nil] at this
      exact mul_ne_zero (Nat.cast_ne_zero.2 M0.ne') (mul_ne_zero one_I one_ne_zero) this.symm
    exact allOf_there hP (full_there z _)

/-- **it goes by its own number and by the whole:** how the rest is spread over the other strips makes no difference -/
theorem goes_by {z z' : Fin n → G} {c : Fin n} (zc : z c = z' c) (e : ∑ s, sq (z s) = ∑ s, sq (z' s)) : q (full z) c = q (full z') c := by
  have own : ∀ v : G, star v * v = ((sq v : ℤ) : G) := fun v => by
    ext
    · simp [sq, Zsqrtd.re_mul]
    · simp [Zsqrtd.im_mul]; ring
  obtain ⟨u, hu⟩ : ∃ u : Fin n → G, ∀ s, u s = z s - z' s := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : G, g = ∑ s, star (u s) * z s := ⟨_, rfl⟩
  have e' : ∑ s, star (z s) * z s = ∑ s, star (z' s) * z' s := by simp only [own]; exact_mod_cast congrArg (Int.cast : ℤ → G) e
  have uu : ∑ s, star (u s) * u s = g + star g := by
    rw [hg, star_sum, ← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← sub_eq_zero.2 e'.symm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hu, star_mul, star_star, star_sub]; ring
  by_cases g0 : g = 0
  · have : ∑ s, sq (u s) = 0 := by
      have : ((∑ s, sq (u s) : ℤ) : G) = 0 := by push_cast; simp only [← own]; rw [uu, g0]; simp
      exact_mod_cast this
    have z0 : ∀ s, u s = 0 := fun s => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg' (u s)).1 this s (Finset.mem_univ s)
      simp only [sq] at this; exact Zsqrtd.ext (by simp; nlinarith [mul_self_nonneg (u s).re, mul_self_nonneg (u s).im]) (by simp; nlinarith [mul_self_nonneg (u s).re, mul_self_nonneg (u s).im])
    rw [show z = z' from funext fun s => sub_eq_zero.1 ((hu s).symm.trans (z0 s))]
  have uc : u c = 0 := by rw [hu, zc, sub_self]
  have pos : 0 < sq g := by
    refine lt_of_le_of_ne (sq_nonneg' g) fun h0 => g0 ?_
    simp only [sq] at h0; exact Zsqrtd.ext (by simp; nlinarith [mul_self_nonneg g.re, mul_self_nonneg g.im]) (by simp; nlinarith [mul_self_nonneg g.re, mul_self_nonneg g.im])
  have hN : (((sq g).toNat : ℕ) : G) = star g * g := by rw [own]; exact_mod_cast congrArg (Int.cast : ℤ → G) (Int.toNat_of_nonneg pos.le)
  have N0 : 0 < (sq g).toNat := by omega
  have first : q (full fun s => 2 * (g * z' s)) c = q (full z) c := by
    refine h.pattern_unnoticed (K := fun s t => (if s = t then g else 0) - u s * star (u t)) N0 (fun a b => ?_) (fun s sc => ?_) fun s => ?_
    · have : ∀ s, star ((if s = a then g else 0) - u s * star (u a)) * ((if s = b then g else 0) - u s * star (u b)) =
          (if s = a then (if a = b then star g * g else 0) - star g * u a * star (u b) else 0) - (if s = b then g * u a * star (u b) else 0) + u a * star (u b) * (star (u s) * u s) := fun s => by
        rw [star_sub, star_mul, star_star, apply_ite star, star_zero]
        by_cases sa : s = a <;> by_cases sb : s = b
        · subst sa; subst sb; simp; ring
        · subst sa; simp [sb]; ring
        · subst sb; simp [sa]; ring
        · simp [sa, sb]; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, uu, hN]
      split_ifs <;> ring
    · simp [uc, sc, Ne.symm sc]
    · simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
      rw [← hg, hu]; ring
  have second : q (full fun s => 2 * (g * z' s)) c = q (full z') c := by
    refine h.pattern_unnoticed (K := fun s t => if s = t then g else 0) N0 (fun a b => ?_) (fun s sc => ?_) fun s => ?_
    · rw [hN]; simp only [apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      split_ifs <;> simp
    · simp [sc, Ne.symm sc]
    · simp [Finset.sum_ite_eq]
  rw [← first, second]

/-- in a full run a strip that comes to nothing isn't found -/
theorem nothing_there (three : 3 ≤ n) {z : Fin n → G} {b s₀ : Fin n} (zb : z b = 0) (z0 : z s₀ ≠ 0) : q (full z) b = 0 := by
  have sb : s₀ ≠ b := fun e => z0 (e ▸ zb)
  have ne : comesTo (full z s₀) ≠ 0 := by
    rw [comesTo_full]; exact mul_ne_zero one_I fun e => z0 (num_inj (e.trans num_zero.symm))
  set w : Runs n := Function.update (full z) b [] with hw
  have ws : ∀ s, comesTo (w s) = comesTo (full z s) := fun s => by
    by_cases e : s = b
    · subst e; rw [hw, Function.update_self, comesTo_full, zb, num_zero, mul_zero]; simp [comesTo]
    · rw [hw, Function.update_of_ne e]
  have others : ∀ c, c ≠ b → q (full z) c = q w c := fun c cb => by
    obtain ⟨a, ba, ca⟩ := one_more three b c
    obtain ⟨y, y1, y2, y3, y4⟩ := h.two_ways_that_cancel w ca.symm cb.symm
    rw [← y4]; refine (congrFun (h.only_the_sums (fun s => (y1 s).trans (ws s)) fun s => iff_of_false ?_ (full_there z s)) c).symm
    by_cases e : s = b
    · subst e; exact y3 (by rw [hw, Function.update_of_ne ba.symm]; exact full_there z a)
    · exact y2 s (by rw [hw, Function.update_of_ne e]; exact full_there z s)
  have one := h.one w s₀ (by rw [ws]; exact ne); have one' := h.one (full z) s₀ ne
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at one one'
  rw [h.nothing w b (by rw [hw, Function.update_self]), zero_add] at one
  rw [Finset.sum_congr rfl fun c hc => others c (Finset.ne_of_mem_erase hc), one] at one'
  linarith

theorem full_squares (four : 4 ≤ n) (z : Fin n → G) {s₀ : Fin n} (z0 : z s₀ ≠ 0) (c : Fin n) : q (full z) c = sq (z c) / ((∑ s, sq (z s) : ℤ) : ℝ) := by
  classical
  have pos : 0 < ∑ s, sq (z s) := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun s _ => sq_nonneg' _) fun h0 => z0 ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg' (z s)).1 h0.symm s₀ (Finset.mem_univ _)
    simp only [sq] at this; exact Zsqrtd.ext (by simp; nlinarith [mul_self_nonneg (z s₀).re, mul_self_nonneg (z s₀).im]) (by simp; nlinarith [mul_self_nonneg (z s₀).re, mul_self_nonneg (z s₀).im])
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∑ s, sq (z s) = T := ⟨_, (Int.toNat_of_nonneg pos.le).symm⟩
  let k : Fin n → G → ℝ := fun s α => if e : ∃ w : Fin n → G, w s = α ∧ ∑ s, sq (w s) = T then q (full e.choose) s else 0
  have hk : ∀ w : Fin n → G, ∑ s, sq (w s) = T → ∀ s, q (full w) s = k s (w s) := fun w hw s => by
    have e : ∃ w' : Fin n → G, w' s = w s ∧ ∑ s, sq (w' s) = T := ⟨w, rfl, hw⟩
    show _ = dite _ _ _
    rw [dif_pos e]; exact h.goes_by e.choose_spec.1.symm (hw.trans e.choose_spec.2.symm)
  have some0 : ∀ w : Fin n → G, ∑ s, sq (w s) = T → ∃ s, w s ≠ 0 := fun w hw => by
    by_contra no; push Not at no; simp only [no, sq_zero, Finset.sum_const_zero] at hw; omega
  have T0 : 0 < T := by omega
  have := it_must_be_the_square four k T0 (fun s => ?_) (fun w hw => ?_) c (z c) (by rw [← hT]; exact Finset.single_le_sum (f := fun s => sq (z s)) (fun s _ => sq_nonneg' _) (Finset.mem_univ c))
  · rw [hk z hT c, this, hT]; simp
  · by_cases e : ∃ w : Fin n → G, w s = 0 ∧ ∑ s, sq (w s) = T
    · obtain ⟨w, w0, hw⟩ := e
      obtain ⟨t, ht⟩ := some0 w hw
      rw [← w0, ← hk w hw s]; exact h.nothing_there (by omega) w0 ht
    · exact dif_neg e
  · obtain ⟨t, ht⟩ := some0 w hw
    simp only [← hk w hw]
    exact h.one _ t (by rw [comesTo_full]; exact mul_ne_zero one_I fun e => ht (num_inj (e.trans num_zero.symm)))

/-- every other strip can be given a moment, and `c` doesn't notice -/
theorem fill (x : Runs n) {a c : Fin n} (ac : a ≠ c) (xa : x a ≠ []) (S : Finset (Fin n)) (cS : c ∉ S) :
    ∃ y : Runs n, (∀ s, comesTo (y s) = comesTo (x s)) ∧ (∀ s, x s ≠ [] → y s ≠ []) ∧ (∀ s ∈ S, y s ≠ []) ∧ q y c = q x c := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x, fun _ => rfl, fun _ => id, by simp, rfl⟩
  | insert b S _ ih =>
    simp only [Finset.mem_insert, not_or] at cS
    obtain ⟨y, y1, y2, y3, y4⟩ := ih cS.2
    obtain ⟨w, w1, w2, w3, w4⟩ := h.two_ways_that_cancel y ac (Ne.symm cS.1)
    refine ⟨w, fun s => (w1 s).trans (y1 s), fun s hs => w2 s (y2 s hs), fun s hs => ?_, w4.trans y4⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact w3 (y2 a xa)
    · exact w2 s (y3 s hs)

/-- **the squares follow.** On four strips or more, unless everything cancels, each strip is found as often as the square of what its moments come to -/
theorem the_squares (four : 4 ≤ n) (x : Runs n) {s₀ : Fin n} (x0 : comesTo (x s₀) ≠ 0) (c : Fin n) : q x c = shares x c := by
  choose z hz using fun s => (as_whole_numbers (x s)).imp fun a h => h.imp fun b h => h.imp fun _ h => h.1
  choose z' hz' using hz
  let w : Fin n → G := fun s => ⟨z s, z' s⟩
  have hw : ∀ s, comesTo (x s) = (1 + I) * num (w s) := fun s => (hz' s).choose_spec
  have w0 : w s₀ ≠ 0 := fun e => x0 (by rw [hw, e, num_zero, mul_zero])
  have ns : ∀ s, normSq (comesTo (x s)) = 2 * sq (w s) := fun s => by
    rw [hw, normSq_mul, normSq_num]; congr 1; simp [normSq_apply]; norm_num
  have goal : sq (w c) / ((∑ s, sq (w s) : ℤ) : ℝ) = shares x c := by
    unfold shares; simp only [ns, ← Finset.mul_sum]; push_cast; rw [mul_div_mul_left _ _ two_ne_zero]
  have at_full : ∀ y : Runs n, (∀ s, comesTo (y s) = comesTo (x s)) → (∀ s, y s ≠ []) → q y c = shares x c := fun y y1 y2 => by
    rw [← goal, ← h.full_squares four w w0 c]
    exact congrFun (h.only_the_sums (fun s => by rw [y1, hw, comesTo_full]) fun s => iff_of_false (y2 s) (full_there w s)) c
  by_cases xc : x c = []
  · have : comesTo (x c) = 0 := by rw [xc]; simp [comesTo]
    rw [h.nothing x c xc]; unfold shares; rw [this]; simp
  by_cases other : ∃ a, a ≠ c ∧ x a ≠ []
  · obtain ⟨a, ac, xa⟩ := other
    obtain ⟨y, y1, y2, y3, y4⟩ := h.fill x ac xa (Finset.univ.erase c) (by simp)
    rw [← y4]; exact at_full y y1 fun s => if e : s = c then e ▸ y2 c xc else y3 s (by simp [e])
  · push Not at other
    have s0 : s₀ = c := by
      by_contra e; exact x0 (by rw [other s₀ e]; simp [comesTo])
    subst s0
    have sum1 := h.one x s₀ x0
    rw [Finset.sum_eq_single s₀ (fun s _ e => h.nothing x s (other s e)) (by simp)] at sum1
    unfold shares
    rw [sum1, Finset.sum_eq_single s₀ (fun s _ e => by rw [other s e]; simp [comesTo]) (by simp), div_self (by simpa using x0)]
end NoTrace

/-! ## 6. The two rules of `RecordStays`, and the step -/
namespace NoTrace
variable {q : Runs n → Fin n → ℝ} (h : NoTrace q)
include h

/-- **two questions in either order** (S3), and with it what a "no" at `s` leaves -/
theorem either_order (four : 4 ≤ n) (x : Runs n) {s₀ : Fin n} (x0 : comesTo (x s₀) ≠ 0) {s o : Fin n} (so : s ≠ o) : q x o * (1 - q (only o x) s) = (1 - q x s) * q (without s x) o := by
  have none : only o x s = [] := by simp [only, so]
  have k := (the_squares_keep_it (n := n)).either x s o so
  rw [the_squares_keep_it.nothing (only o x) s none] at k
  rw [h.nothing (only o x) s none, h.the_squares four x x0, h.the_squares four x x0, k]
  by_cases more : ∃ t, comesTo (without s x t) ≠ 0
  · obtain ⟨t, ht⟩ := more; rw [h.the_squares four _ ht]
  · push Not at more
    have rest : ∀ t, t ≠ s → comesTo (x t) = 0 := fun t ts => by have := more t; rwa [without, Function.update_of_ne ts] at this
    have s0 : s₀ = s := by by_contra e; exact x0 (rest s₀ e)
    have : shares x s = 1 := by
      unfold shares; rw [Finset.sum_eq_single s (fun t _ ts => by rw [rest t ts, map_zero]) (by simp), div_self (by rw [← s0]; simpa using x0)]
    rw [this]; ring

/-- **two mirrors side by side** (S5) -/
theorem the_two_mirrors (four : 4 ≤ n) (a b c d : Fin n) (x : Runs n) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (only4 : ∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → x s = []) {s₀ : Fin n} (x0 : comesTo (x s₀) ≠ 0) :
    q (mirrors a b c d x) a + q (mirrors a b c d x) b = q x a + q x b := by
  have k := (the_squares_keep_it (n := n)).mirror a b c d x ab ac ad bc bd cd only4
  have some' : ∃ t, comesTo (mirrors a b c d x t) ≠ 0 := by
    by_contra no; push Not at no
    have ma := no a; have mb := no b; have mc := no c; have md := no d
    simp only [mirrors, if_true, if_neg ab.symm, if_neg ac.symm, if_neg ad.symm, if_neg bc.symm, if_neg bd.symm, if_neg cd.symm, comesTo_two, comesTo_away] at ma mb mc md
    have two : (2 : ℂ) ≠ 0 := two_ne_zero
    by_cases e1 : s₀ = a
    · exact x0 (by rw [e1]; exact mul_left_cancel₀ two (by linear_combination ma + mb))
    by_cases e2 : s₀ = b
    · exact x0 (by rw [e2]; exact mul_left_cancel₀ two (by linear_combination ma - mb))
    by_cases e3 : s₀ = c
    · exact x0 (by rw [e3]; exact mul_left_cancel₀ two (by linear_combination mc + md))
    by_cases e4 : s₀ = d
    · exact x0 (by rw [e4]; exact mul_left_cancel₀ two (by linear_combination mc - md))
    exact x0 (by rw [only4 s₀ e1 e2 e3 e4]; simp [comesTo])
  obtain ⟨t, ht⟩ := some'
  rw [h.the_squares four _ ht, h.the_squares four _ ht, h.the_squares four x x0, h.the_squares four x x0, k]

/-- a step of all -/
theorem a_step_of_all (x : Runs n) : q (fun s => (x s).map turn) = q x := by
  funext c
  have := h.elsewhere [⟨1, fun _ => 1⟩] c (nothing_lost (N := 1) one_pos fun z => by
    funext s; simp [sums, Doing.back, I_pow_three, one_back]; rw [← mul_assoc, I_mul_I]; ring) (by intro P hP; simp at hP; rw [hP]; rfl) x
  rw [← this]; congr 1; funext s; simp [allOf]
end NoTrace

/-! ## 7. The squares keep the rules, and the balls all but the round -/

theorem there_and_back (F : List (Doing n)) (a b : Fin n → ℂ) : ∑ s, star (sums F a s) * b s = ∑ s, star (a s) * sums (F.map Doing.back) b s := by
  induction F with
  | nil => simp [sums]
  | cons P F ih =>
    have one : ∑ s, star (I ^ P.steps s * a (P.src s)) * b s = ∑ s, star (a s) * (I ^ (3 * P.steps (P.src.symm s)) * b (P.src.symm s)) := by
      rw [← Equiv.sum_comp P.src (fun s => star (a s) * (I ^ (3 * P.steps (P.src.symm s)) * b (P.src.symm s)))]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : star (I ^ P.steps s) = I ^ (3 * P.steps s) := by rw [star_pow, pow_mul, I_pow_three]; simp
      rw [Equiv.symm_apply_apply, star_mul, this]; ring
    simp only [sums, List.map_cons, List.sum_cons, star_add, add_mul, mul_add, Finset.sum_add_distrib] at ih ⊢
    rw [one, ih]; rfl
theorem as_a_product (z : ℂ) : star z * z = (normSq z : ℂ) := by rw [mul_comm]; exact mul_conj z
theorem whole {F : List (Doing n)} {N : ℕ} (hN : ∀ x s, comesTo (allOf (F.map Doing.back) (allOf F x) s) = N * comesTo (x s)) (x : Runs n) :
    ∑ s, normSq (comesTo (allOf F x s)) = N * ∑ s, normSq (comesTo (x s)) := by
  have k := there_and_back F (fun s => comesTo (x s)) (fun s => comesTo (allOf F x s))
  simp only [← comesTo_allOf, hN, as_a_product] at k
  have : ∀ s, star (comesTo (x s)) * ((N : ℂ) * comesTo (x s)) = N * (normSq (comesTo (x s)) : ℂ) := fun s => by rw [← as_a_product]; ring
  simp only [this, ← Finset.mul_sum] at k; exact_mod_cast k
theorem left_alone {F : List (Doing n)} {c : Fin n} (hc : LeftAlone F c) (x : Runs n) : comesTo (allOf F x c) = (F.map fun P => I ^ P.steps c).sum * comesTo (x c) := by
  rw [comesTo_allOf, ← List.sum_map_mul_right]; unfold sums; congr 1
  exact List.map_congr_left fun P hP => by rw [hc P hP]
theorem its_own {F : List (Doing n)} {c : Fin n} (hc : LeftAlone F c) {N : ℕ} (hN : ∀ x s, comesTo (allOf (F.map Doing.back) (allOf F x) s) = N * comesTo (x s)) (x : Runs n) :
    normSq (comesTo (allOf F x c)) = N * normSq (comesTo (x c)) := by
  let y : Runs n := Function.update (fun _ => []) c [(true, true)]
  have y0 : ∀ s, s ≠ c → allOf F y s = [] := fun s sc => by
    simp only [allOf, List.flatMap_eq_nil_iff, List.map_eq_nil_iff]
    exact fun P hP => Function.update_of_ne (fun e => sc (P.src.injective (e.trans (hc P hP).symm))) _ _
  have k := whole hN y
  rw [Finset.sum_eq_single c (fun s _ sc => by rw [y0 s sc]; simp [comesTo]) (by simp), Finset.sum_eq_single c (fun s _ sc => by simp [y, sc, comesTo]) (by simp), left_alone hc, normSq_mul] at k
  have v : normSq (comesTo (y c)) ≠ 0 := by simp [y, comesTo, val, normSq_apply]
  rw [left_alone hc, normSq_mul, mul_right_cancel₀ v k]

/-- **the squares keep every rule** -/
theorem the_squares_keep_them : NoTrace (shares (n := n)) where
  order x y e := by
    have : ∀ s, comesTo (x s) = comesTo (y s) := fun s => ((e s).map val).sum_eq
    unfold shares; simp only [this]
  round x s _ := by
    have : ∀ t, comesTo (Function.update x s (x s ++ cycle) t) = comesTo (x t) := fun t => by
      by_cases e : t = s
      · subst e; rw [Function.update_self, comesTo_two, comesTo_cycle, add_zero]
      · rw [Function.update_of_ne e]
    unfold shares; simp only [this]
  nothing := the_squares_keep_it.nothing
  one x s hs := by
    unfold shares; rw [← Finset.sum_div, div_self]
    exact fun e => hs (normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => normSq_nonneg _).1 e s (Finset.mem_univ s)))
  elsewhere F c lost hc x := by
    obtain ⟨N, N0, hN⟩ := lost
    unfold shares; rw [whole hN, its_own hc hN, mul_div_mul_left _ _ (by positivity)]

/-- every moment counts for one, as with balls -/
noncomputable def balls (x : Runs n) (o : Fin n) : ℝ := (x o).length / ((∑ s, (x s).length : ℕ) : ℝ)
theorem moments_of (F : List (Doing n)) (x : Runs n) (s : Fin n) : (allOf F x s).length = (F.map fun P => (x (P.src s)).length).sum := by
  simp [allOf, List.length_flatMap]
/-- **balls keep the sentence, and all the rules but the round** -/
theorem balls_keep_all_but_the_round :
    (∀ x y : Runs n, (∀ s, (x s).Perm (y s)) → balls x = balls y) ∧ (∀ (x : Runs n) s, x s = [] → balls x s = 0) ∧ (∀ (x : Runs n) s, comesTo (x s) ≠ 0 → ∑ o, balls x o = 1) ∧
      (∀ F c, NothingLost F → LeftAlone F c → ∀ x : Runs n, balls (allOf F x) c = balls x c) ∧ (2 ≤ n → ∃ (x : Runs n) (s : Fin n), x s ≠ [] ∧ balls (Function.update x s (x s ++ cycle)) ≠ balls x) := by
  refine ⟨fun x y e => ?_, fun x s e => ?_, fun x s hs => ?_, fun F c lost hc x => ?_, fun two => ?_⟩
  · have : ∀ s, (x s).length = (y s).length := fun s => (e s).length_eq
    funext o; unfold balls; simp only [this]
  · simp [balls, e]
  · have : 0 < ∑ s, (x s).length := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨s, Finset.mem_univ s, List.length_pos_iff.2 fun e => hs (by rw [e]; simp [comesTo])⟩
    unfold balls; rw [← Finset.sum_div, ← Nat.cast_sum, div_self (by positivity)]
  · have L0 : F.length ≠ 0 := fun e => by
      obtain ⟨N, N0, hN⟩ := lost
      have := hN (fun _ => [(true, true)]) c
      rw [List.length_eq_zero_iff.1 e] at this
      simp [allOf, comesTo, val, N0.ne'] at this
      exact one_I this
    have own : (allOf F x c).length = F.length * (x c).length := by
      rw [moments_of, List.map_congr_left (g := fun _ => (x c).length) fun P hP => by rw [hc P hP]]; simp
    have all : ∑ s, (allOf F x s).length = F.length * ∑ s, (x s).length := by
      simp only [moments_of]; clear L0 own lost hc
      induction F with
      | nil => simp
      | cons P F ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]; rw [ih, Equiv.sum_comp P.src (fun s => (x s).length)]; ring
    unfold balls; rw [own, all]; push_cast
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 L0)
  · let a : Fin n := ⟨0, by omega⟩; let b : Fin n := ⟨1, by omega⟩
    have ba : b ≠ a := by simp [a, b, Fin.ext_iff]
    refine ⟨fun _ => [(true, true)], a, by simp, fun e => ?_⟩
    have := congrFun e b
    have more : ∑ s, (Function.update (fun _ => [(true, true)]) a ([(true, true)] ++ cycle) s : List (Bool × Bool)).length = n + 4 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self, Finset.sum_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]]
      simp [cycle]; omega
    unfold balls at this; rw [more, Function.update_of_ne ba] at this
    simp at this

end Minimal.Stages.Own
