/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import NothingKeepsTheOrder
import OneNumberLeft

/-!
**One number is left without the mirror: a second proof, by another road.**
Say nothing of the mirror or of rounds. Then how often it's found at a place is `u` parts the squares and `1 - u` parts the number of moments, with one `u` for every run and every number of places (`one_number`). `u` can be read off one run on three places.
The road: what a place shows goes by what it has had and by the two totals (`same`). So its moments can be traded, one by one, for single moments and for pairs that cancel (`by_totals`). What's done to one of two then brings any run to the totals of the one run that's kept for comparison.
Last, on the older road, where two questions about different places may be asked in either order, one number is left as well (`OneNumberLeft`). There one experiment says nothing of the other runs (`on_the_other_road`): a place that has all of the square can be found as seldom as one likes.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Drift
open Simple (turn val)
open Minimal.Stages.Own.Two.Order
open Minimal.Stages.Own.Two.Back (partly partly_found)

variable {n : ℕ}

/-! ## 1. How much a list of moments is -/

/-- what a list comes to, in whole numbers -/
noncomputable def cnt (l : List (Bool × Bool)) : G := (as_sum l).choose
theorem cnt_is (l : List (Bool × Bool)) : comesTo l = (1 + I) * num (cnt l) := (as_sum l).choose_spec
/-- the square of what a list comes to, with one moment as the unit -/
noncomputable def amt (l : List (Bool × Bool)) : ℕ := (sq (cnt l)).toNat
theorem amt_sq (l : List (Bool × Bool)) : (amt l : ℤ) = sq (cnt l) := Int.toNat_of_nonneg (sq_nonneg' _)
theorem amt_is (l : List (Bool × Bool)) : normSq (comesTo l) = 2 * amt l := by
  rw [cnt_is, map_mul, normSq_num, show normSq (1 + I) = 2 by simp [normSq_apply]; norm_num, ← amt_sq]; push_cast; ring
theorem amt_zero {l : List (Bool × Bool)} : amt l = 0 ↔ comesTo l = 0 := by
  rw [← normSq_eq_zero, amt_is]; simp
theorem amt_nil : amt [] = 0 := amt_zero.2 (by simp [comesTo])
theorem amt_single : amt [(true, true)] = 1 := by
  have := amt_is [(true, true)]
  have k : normSq (comesTo [(true, true)]) = 2 := by simp [comesTo, val, normSq_apply]; norm_num
  rw [k] at this; have : (amt [(true, true)] : ℝ) = 1 := by linarith
  exact_mod_cast this
theorem amt_pair : amt [(true, true), (false, false)] = 0 := amt_zero.2 (by simp [comesTo, val]; ring)

/-! ## 2. What is put in -/

/-- a run with `m` places more, where it hasn't been -/
def wide (m : ℕ) (x : Runs n) : Runs (n + m) := Fin.append x fun _ => []
theorem wide_at (m : ℕ) (x : Runs n) (i : Fin n) : wide m x (Fin.castAdd m i) = x i := Fin.append_left _ _ _
theorem wide_new (m : ℕ) (x : Runs n) (i : Fin m) : wide m x (Fin.natAdd n i) = [] := Fin.append_right _ _ _
theorem wide_left (m : ℕ) {x : Runs n} (h : NotAll x) : NotAll (wide m x) := by obtain ⟨i, hi⟩ := h; exact ⟨Fin.castAdd m i, by rwa [wide_at]⟩
theorem wide_sum (m : ℕ) (x : Runs n) (f : List (Bool × Bool) → ℕ) (f0 : f [] = 0) : ∑ i, f (wide m x i) = ∑ i, f (x i) := by
  rw [Fin.sum_univ_add]; simp [wide_at, wide_new, f0]

/-- **no mirror and no round in it:** it's found somewhere, and never where it hasn't been; what is done among the other strips isn't noticed at this one; and places more, where it hasn't been, change nothing -/
structure Free (s : ∀ n, Runs n → Fin n → ℝ) : Prop where
  one : ∀ n (x : Runs n), NotAll x → ∑ o, s n x o = 1
  nothing : ∀ n (x : Runs n) i, NotAll x → x i = [] → s n x i = 0
  elsewhere : ∀ n F c, NothingLost F → LeftAlone F c → ∀ x : Runs n, NotAll x → s n (allOf F x) c = s n x c
  wider : ∀ n m (x : Runs n), NotAll x → ∀ c, s (n + m) (wide m x) (Fin.castAdd m c) = s n x c

/-! ## 3. A place shows what it has had, and the totals -/

/-- swelled, and then beside single moments -/
theorem to_singles {q : Runs n → Fin n → ℝ} (el : ∀ F c, NothingLost F → LeftAlone F c → ∀ x : Runs n, NotAll x → q (allOf F x) c = q x c)
    {z : Runs n} {c : Fin n} {K : Finset (Fin n)} (cK : c ∉ K) (supp : ∀ i, i ≠ c → z i ≠ [] → i ∈ K) {Lam kap : ℕ} (hL : ∑ i ∈ Finset.univ.erase c, (z i).length = Lam)
    (hk : ∑ i ∈ Finset.univ.erase c, amt (z i) = kap) (k0 : 0 < kap) (z0 : NotAll z) (hK : K.card = 4 * Lam * Lam * kap) :
    q z c = q (besideSingles (allOf (swell n (2 * Lam) (Lam * (2 * kap - 1))) z c) c K) c := by
  classical
  have L0 : 0 < Lam := by
    by_contra L0
    have : ∀ i ∈ Finset.univ.erase c, amt (z i) = 0 := fun i hi => by
      have := (Finset.sum_eq_zero_iff.1 (hL.trans (by omega : Lam = 0))) i hi
      rw [List.length_eq_zero_iff.1 this, amt_nil]
    rw [Finset.sum_eq_zero this] at hk; omega
  obtain ⟨F, hF⟩ : ∃ F, F = swell n (2 * Lam) (Lam * (2 * kap - 1)) := ⟨_, rfl⟩
  have lost : NothingLost F := by rw [hF]; exact swell_lossless (by omega)
  have alone : LeftAlone F c := fun P hP => by rw [hF] at hP; rw [swell_stays P hP]; rfl
  have Ksub : K ⊆ Finset.univ.erase c := fun i hi => Finset.mem_erase.2 ⟨fun e => cK (e ▸ hi), Finset.mem_univ i⟩
  have over : ∀ f : List (Bool × Bool) → ℕ, f [] = 0 → ∑ i ∈ K, f (z i) = ∑ i ∈ Finset.univ.erase c, f (z i) := fun f f0 =>
    Finset.sum_subset Ksub fun i hi iK => by
      have : z i = [] := by_contra fun q => iK (supp i (Finset.ne_of_mem_erase hi) q)
      rw [this, f0]
  have amount : 2 * Lam + 2 * (Lam * (2 * kap - 1)) = 4 * Lam * kap := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0.ne'
    rw [show 2 * k.succ - 1 = 2 * k + 1 by omega]; simp only [Nat.succ_eq_add_one]; ring
  rw [← hF, ← el F c lost alone z z0]
  refine beside_singles el cK (Finset.card_pos.1 (by rw [hK]; positivity)) (fun i => ((2 * Lam : ℕ) : G) * cnt (z i)) (fun i _ => ?_) (fun i iK ic => ?_) ?_ ?_
  · rw [comesTo_allOf, hF, swell_does, cnt_is, num_mul, num_nat]; ring
  · refine List.length_eq_zero_iff.1 ?_
    have : z i = [] := by_contra fun q => iK (supp i ic q)
    rw [hF, swell_long, this]; simp
  · simp only [hF, swell_long]
    rw [← Finset.mul_sum, over List.length rfl, hL, amount, hK]; ring
  · have sm : ∀ i, sq (((2 * Lam : ℕ) : G) * cnt (z i)) = (2 * Lam : ℕ) * (2 * Lam : ℕ) * (amt (z i) : ℤ) := fun i => by rw [amt_sq]; simp only [sq]; simp [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
    simp only [sm]
    rw [← Finset.mul_sum, ← Nat.cast_sum, over amt amt_nil, hk, hK]; push_cast; ring

/-- one place's moments are traded for single moments at `S` and for pairs that cancel at `R` -/
theorem traded {g : Fin n → ℝ} {c : Fin n} {S R : Finset (Fin n)} (cS : c ∉ S) (cR : c ∉ R) (SR : Disjoint S R) (gS : ∀ i ∈ S, g i = 0) (gR : ∀ i ∈ R, g i = 0) (a b : ℝ) :
    ∑ i, (if i = c then 0 else if i ∈ S then a else if i ∈ R then b else g i) = ∑ i, g i - g c + S.card * a + R.card * b := by
  classical
  have : ∀ i, (if i = c then 0 else if i ∈ S then a else if i ∈ R then b else g i) = g i - (if i = c then g c else 0) + (if i ∈ S then a else 0) + (if i ∈ R then b else 0) := fun i => by
    by_cases ic : i = c
    · subst ic; simp [cS, cR]
    · by_cases iS : i ∈ S
      · simp [ic, iS, Finset.disjoint_left.1 SR iS, gS i iS]
      · by_cases iR : i ∈ R
        · simp [ic, iS, iR, gR i iR]
        · simp [ic, iS, iR]
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

abbrev single : List (Bool × Bool) := [(true, true)]
abbrev pair : List (Bool × Bool) := [(true, true), (false, false)]

namespace Free
variable {s : ∀ n, Runs n → Fin n → ℝ} (h : Free s)
include h

/-- what a place has had goes over to one where it hasn't been, and its share goes with it -/
theorem moved {x : Runs n} (x0 : NotAll x) {a f : Fin n} (af : a ≠ f) (xf : x f = []) : s n (fun i => x (Equiv.swap a f i)) f = s n x a := by
  classical
  let F : List (Doing n) := [⟨Equiv.swap a f, fun _ => 0⟩]
  have hF : allOf F x = fun i => x (Equiv.swap a f i) := by funext i; simp [F, allOf]
  have lost : NothingLost F := lossless_by (A := fun i t => if t = Equiv.swap a f i then 1 else 0) (N := 1) (fun v i => by simp [F, sums]) Nat.one_pos fun b c => by
    by_cases bc : b = c
    · subst bc; rw [if_pos rfl, Finset.sum_eq_single (Equiv.swap a f b) (fun i _ ib => by rw [if_neg fun e => ib (by rw [e, Equiv.swap_apply_self])]; simp) (by simp)]; simp
    · rw [if_neg bc]; refine Finset.sum_eq_zero fun i _ => ?_
      by_cases ib : b = Equiv.swap a f i
      · rw [if_neg (show ¬ c = Equiv.swap a f i from fun e => bc (ib.trans e.symm))]; simp
      · rw [if_neg ib]; simp
  have y0 : NotAll (allOf F x) := still_there lost x0
  have e := (h.one n _ y0).trans (h.one n x x0).symm
  have others : ∀ i, i ≠ a → i ≠ f → s n (allOf F x) i = s n x i := fun i ia iF => h.elsewhere n F i lost (fun P hP => by
    simp only [F, List.mem_singleton] at hP; subst hP; exact Equiv.swap_apply_of_ne_of_ne ia iF) x x0
  have fm : f ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨af.symm, Finset.mem_univ f⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ fm, ← Finset.add_sum_erase _ (s n x) (Finset.mem_univ a), ← Finset.add_sum_erase _ (s n x) fm,
    Finset.sum_congr rfl fun i hi => others i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi), h.nothing n x f x0 xf,
    h.nothing n _ a y0 (by rw [hF]; simp [xf])] at e
  rw [← hF]; linarith

/-- **what a place shows goes by what it has had and by the two totals:** in whatever run, and whichever place it is -/
theorem same {z z' : Runs n} {c c' : Fin n} (l : z c = z' c') (live : ∃ i, i ≠ c ∧ comesTo (z i) ≠ 0) (len : ∑ i, (z i).length = ∑ i, (z' i).length) (am : ∑ i, amt (z i) = ∑ i, amt (z' i)) : s n z c = s n z' c' := by
  classical
  obtain ⟨Lam, hL⟩ : ∃ L, L = ∑ i ∈ Finset.univ.erase c, (z i).length := ⟨_, rfl⟩
  obtain ⟨kap, hk⟩ : ∃ k, k = ∑ i ∈ Finset.univ.erase c, amt (z i) := ⟨_, rfl⟩
  have part : ∀ (w : Runs n) d (f : List (Bool × Bool) → ℕ), f (w d) + ∑ i ∈ Finset.univ.erase d, f (w i) = ∑ i, f (w i) := fun w d f => Finset.add_sum_erase _ (fun i => f (w i)) (Finset.mem_univ d)
  have hL' : Lam = ∑ i ∈ Finset.univ.erase c', (z' i).length := by have a := part z c List.length; have b := part z' c' List.length; rw [l] at a; omega
  have hk' : kap = ∑ i ∈ Finset.univ.erase c', amt (z' i) := by have a := part z c amt; have b := part z' c' amt; rw [l] at a; omega
  have k0 : 0 < kap := by
    obtain ⟨i, ic, hi⟩ := live
    rw [hk]; exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_erase.2 ⟨ic, Finset.mem_univ i⟩, Nat.pos_of_ne_zero fun e => hi (amt_zero.1 e)⟩
  have z0 : NotAll z := by obtain ⟨i, _, hi⟩ := live; exact ⟨i, hi⟩
  have z0' : NotAll z' := by
    by_contra no
    have : ∀ i ∈ Finset.univ.erase c', amt (z' i) = 0 := fun i _ => amt_zero.2 (by_contra fun e => no ⟨i, e⟩)
    rw [hk', Finset.sum_eq_zero this] at k0; omega
  obtain ⟨m, hm⟩ : ∃ m, m = 4 * Lam * Lam * kap := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin (n + (m + 1)), f = Fin.natAdd n 0 := ⟨_, rfl⟩
  have nf : ∀ d : Fin n, Fin.castAdd (m + 1) d ≠ f := fun d e => by
    have := congrArg Fin.val e; rw [hf] at this; simp at this; have := d.isLt; omega
  -- each of the two, with what is asked of put at the new place
  let Z : Runs n → Fin n → Runs (n + (m + 1)) := fun w d i => wide (m + 1) w (Equiv.swap (Fin.castAdd (m + 1) d) f i)
  have Zf : ∀ w d, Z w d f = w d := fun w d => by simp only [Z, Equiv.swap_apply_right, wide_at]
  have Zs : ∀ w d, NotAll w → s _ (Z w d) f = s n w d := fun w d w0 => by
    rw [← h.wider n (m + 1) w w0 d]; exact h.moved (wide_left _ w0) (nf d) (by rw [hf]; exact wide_new _ _ _)
  have Zt : ∀ w d (g : List (Bool × Bool) → ℕ), g [] = 0 → ∑ i ∈ Finset.univ.erase f, g (Z w d i) = ∑ i ∈ Finset.univ.erase d, g (w i) := fun w d g g0 => by
    have a := Finset.add_sum_erase Finset.univ (fun i => g (Z w d i)) (Finset.mem_univ f)
    have b := part w d g
    have t : ∑ i, g (Z w d i) = ∑ i, g (w i) := by
      rw [← wide_sum (m + 1) w g g0]; exact Equiv.sum_comp (Equiv.swap (Fin.castAdd (m + 1) d) f) fun i => g (wide (m + 1) w i)
    simp only [Zf] at a; omega
  have Zl : ∀ w d, NotAll w → NotAll (Z w d) := fun w d w0 => by
    obtain ⟨i, hi⟩ := wide_left (m + 1) w0; exact ⟨Equiv.swap (Fin.castAdd (m + 1) d) f i, by simpa [Z] using hi⟩
  let S : Runs (n + (m + 1)) → Finset (Fin (n + (m + 1))) := fun w => (Finset.univ.erase f).filter fun i => w i ≠ []
  have Sc : ∀ w, (S w).card ≤ ∑ i ∈ Finset.univ.erase f, (w i).length := fun w => by
    rw [Finset.card_eq_sum_ones]
    calc ∑ i ∈ S w, 1 ≤ ∑ i ∈ S w, (w i).length := Finset.sum_le_sum fun i hi => List.length_pos_iff.2 (Finset.mem_filter.1 hi).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have L1 := Zt z c List.length rfl; have L2 := Zt z' c' List.length rfl
  have k1 := Zt z c amt amt_nil; have k2 := Zt z' c' amt amt_nil
  rw [← hL] at L1; rw [← hL'] at L2; rw [← hk] at k1; rw [← hk'] at k2
  have L0 : 0 < Lam := by
    by_contra L0
    have : ∀ i ∈ Finset.univ.erase c, amt (z i) = 0 := fun i hi => by
      have := (Finset.sum_eq_zero_iff.1 (hL.symm.trans (by omega : Lam = 0))) i hi
      rw [List.length_eq_zero_iff.1 this, amt_nil]
    rw [Finset.sum_eq_zero this] at hk; omega
  obtain ⟨K, K1, K2, K3⟩ := Finset.exists_subsuperset_card_eq (s := S (Z z c) ∪ S (Z z' c')) (t := Finset.univ.erase f) (n := m)
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (by have a := Sc (Z z c); have b := Sc (Z z' c'); rw [L1] at a; rw [L2] at b
        refine (Finset.card_union_le _ _).trans ((add_le_add a b).trans ?_); rw [hm]; nlinarith [Nat.mul_pos L0 k0])
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
  have fK : f ∉ K := fun q => (Finset.mem_erase.1 (K2 q)).1 rfl
  have inK : ∀ w, S w ⊆ K → ∀ i, i ≠ f → w i ≠ [] → i ∈ K := fun w hw i iF hi => hw (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨iF, Finset.mem_univ i⟩, hi⟩)
  rw [← Zs z c z0, ← Zs z' c' z0', to_singles (h.elsewhere _) fK (inK _ (Finset.union_subset_left K1)) L1 k1 k0 (Zl z c z0) (K3.trans hm),
    to_singles (h.elsewhere _) fK (inK _ (Finset.union_subset_right K1)) L2 k2 k0 (Zl z' c' z0') (K3.trans hm)]
  have : allOf (swell (n + (m + 1)) (2 * Lam) (Lam * (2 * kap - 1))) (Z z c) f = allOf (swell (n + (m + 1)) (2 * Lam) (Lam * (2 * kap - 1))) (Z z' c') f := by
    unfold allOf; refine List.flatMap_congr fun P hP => ?_
    rw [swell_stays P hP]; simp only [Equiv.Perm.coe_one, id, Zf, l]
  rw [this]

/-- **with the totals held, each share is so much for the square and so much for each moment.** For runs in which every place has its square in moments, and then pairs; in which two places at least come to something; and with room -/
theorem by_totals (N A T : ℕ) : ∃ α β : ℝ, ∀ z : Runs N, ∑ i, amt (z i) = A → ∑ i, (z i).length = T → (∀ i, ∃ p, (z i).length = amt (z i) + 2 * p) →
    (∃ p q, p ≠ q ∧ comesTo (z p) ≠ 0 ∧ comesTo (z q) ≠ 0) → T ≤ (Finset.univ.filter fun i => z i = []).card → ∀ c, s N z c = α * amt (z c) + β * (z c).length := by
  classical
  by_cases ex : ∃ z : Runs N, ∑ i, amt (z i) = A ∧ ∑ i, (z i).length = T ∧ (∀ i, ∃ p, (z i).length = amt (z i) + 2 * p) ∧ (∃ p q, p ≠ q ∧ comesTo (z p) ≠ 0 ∧ comesTo (z q) ≠ 0) ∧ T ≤ (Finset.univ.filter fun i => z i = []).card
  swap
  · exact ⟨0, 0, fun z h1 h2 h3 h4 h5 => absurd ⟨z, h1, h2, h3, h4, h5⟩ ex⟩
  obtain ⟨w, w1, w2, w3, ⟨p, q, pq, wp, wq⟩, w5⟩ := ex
  choose ps hps using w3
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ i, ps i := ⟨_, rfl⟩
  have TA : T = A + 2 * P := by rw [← w2, ← w1, hP, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hps i
  have A2 : 2 ≤ A := by
    rw [← w1, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨pq.symm, Finset.mem_univ q⟩)]
    have := Nat.pos_of_ne_zero fun e => wp (amt_zero.1 e); have := Nat.pos_of_ne_zero fun e => wq (amt_zero.1 e); omega
  have TN : T ≤ N := w5.trans ((Finset.card_filter_le _ _).trans (by simp))
  obtain ⟨A0, _, hA0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) (n := A) (by simp; omega)
  obtain ⟨B0, B1, hB0⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ A0) (n := P) (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hA0]; simp; omega)
  have AB : Disjoint A0 B0 := Finset.disjoint_left.2 fun i ha hb => (Finset.mem_sdiff.1 (B1 hb)).2 ha
  -- the run with single moments and pairs only
  let C : Runs N := fun i => if i ∈ A0 then single else if i ∈ B0 then pair else []
  have Ct : ∀ f : List (Bool × Bool) → ℕ, f [] = 0 → ∑ i, f (C i) = A * f single + P * f pair := fun f f0 => by
    have : ∀ i, f (C i) = (if i ∈ A0 then f single else 0) + (if i ∈ B0 then f pair else 0) := fun i => by
      by_cases a : i ∈ A0
      · simp [C, a, Finset.disjoint_left.1 AB a]
      · by_cases b : i ∈ B0 <;> simp [C, a, b, f0]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, hA0, hB0]
  have CA : ∑ i, amt (C i) = A := by rw [Ct amt amt_nil, amt_single, amt_pair]; ring
  have CT : ∑ i, (C i).length = T := by rw [Ct List.length rfl, TA]; simp; ring
  have s0 : comesTo single ≠ 0 := fun e => by have := amt_zero.2 e; rw [amt_single] at this; omega
  obtain ⟨a0, a1, h0, h1, a01⟩ := Finset.one_lt_card_iff.1 (show 1 < A0.card by omega)
  have Ca : ∀ i ∈ A0, C i = single := fun i hi => by simp [C, hi]
  have Cb : ∀ i ∈ B0, C i = pair := fun i hi => by simp [C, hi, Finset.disjoint_right.1 AB hi]
  -- a single moment shows the same everywhere, and so does a pair
  have singles : ∀ (y : Runs N) i, y i = single → ∑ i, amt (y i) = A → ∑ i, (y i).length = T → s N y i = s N C a0 := fun y i yi yA yT =>
    (h.same (z := C) (c := a0) ((Ca a0 h0).trans yi.symm) ⟨a1, a01.symm, by rw [Ca a1 h1]; exact s0⟩ (CT.trans yT.symm) (CA.trans yA.symm)).symm
  obtain ⟨β1, pairs⟩ : ∃ β1 : ℝ, 0 < P → ∀ (y : Runs N) i, y i = pair → ∑ i, amt (y i) = A → ∑ i, (y i).length = T → s N y i = β1 := by
    by_cases P0 : 0 < P
    · obtain ⟨b0, hb⟩ := Finset.card_pos.1 (hB0.symm ▸ P0)
      exact ⟨s N C b0, fun _ y i yi yA yT => (h.same (z := C) (c := b0) ((Cb b0 hb).trans yi.symm) ⟨a0, fun e => Finset.disjoint_left.1 AB h0 (e ▸ hb), by rw [Ca a0 h0]; exact s0⟩ (CT.trans yT.symm) (CA.trans yA.symm)).symm⟩
    · exact ⟨0, fun q => absurd q P0⟩
  refine ⟨s N C a0 - β1 / 2, β1 / 2, fun z zA zT zp zl zr c => ?_⟩
  obtain ⟨p, q, pq, hp, hq⟩ := zl
  have z0 : NotAll z := ⟨p, hp⟩
  by_cases zc : z c = []
  · rw [h.nothing N z c z0 zc, zc, amt_nil]; simp
  obtain ⟨m, hm⟩ := zp c
  have cT : (z c).length ≤ T := by rw [← zT]; exact Finset.single_le_sum (f := fun i => (z i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  have mP : m ≤ P := by
    choose zs hzs using zp
    have : T = A + 2 * ∑ i, zs i := by rw [← zT, ← zA, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hzs i
    have := Finset.single_le_sum (f := zs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    have := hzs c; omega
  obtain ⟨S, S1, hS⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter fun i => z i = []) (n := amt (z c)) (by omega)
  obtain ⟨R, R1, hR⟩ := Finset.exists_subset_card_eq (s := (Finset.univ.filter fun i => z i = []) \ S) (n := m) (by rw [Finset.card_sdiff_of_subset S1]; omega)
  have eS : ∀ i ∈ S, z i = [] := fun i hi => (Finset.mem_filter.1 (S1 hi)).2
  have eR : ∀ i ∈ R, z i = [] := fun i hi => (Finset.mem_filter.1 (Finset.mem_sdiff.1 (R1 hi)).1).2
  have cS : c ∉ S := fun q => zc (eS c q)
  have cR : c ∉ R := fun q => zc (eR c q)
  have SR : Disjoint S R := Finset.disjoint_right.2 fun i hi => (Finset.mem_sdiff.1 (R1 hi)).2
  let y : Runs N := fun i => if i = c then [] else if i ∈ S then single else if i ∈ R then pair else z i
  have yt : ∀ f : List (Bool × Bool) → ℕ, f [] = 0 → amt (z c) * f single + m * f pair = f (z c) → ∑ i, f (y i) = ∑ i, f (z i) := fun f f0 e => by
    have t := traded (g := fun i => (f (z i) : ℝ)) cS cR SR (fun i hi => by simp only [eS i hi, f0, Nat.cast_zero]) (fun i hi => by simp only [eR i hi, f0, Nat.cast_zero]) (f single) (f pair)
    have u : ∀ i, (f (y i) : ℝ) = if i = c then 0 else if i ∈ S then (f single : ℝ) else if i ∈ R then (f pair : ℝ) else (f (z i) : ℝ) := fun i => by
      simp only [y]; split_ifs <;> simp [f0]
    rw [← Finset.sum_congr rfl fun i _ => u i, hS, hR] at t
    have e' : (amt (z c) : ℝ) * f single + m * f pair = f (z c) := by exact_mod_cast e
    have : (∑ i, (f (y i) : ℝ)) = ∑ i, (f (z i) : ℝ) := by rw [t]; linarith
    exact_mod_cast this
  have yA : ∑ i, amt (y i) = A := (yt amt amt_nil (by rw [amt_single, amt_pair]; ring)).trans zA
  have yT : ∑ i, (y i).length = T := (yt List.length rfl (by rw [hm]; simp; ring)).trans zT
  have y0 : NotAll y := by
    by_contra no
    have : ∀ i ∈ Finset.univ, amt (y i) = 0 := fun i _ => amt_zero.2 (by_contra fun e => no ⟨i, e⟩)
    rw [Finset.sum_eq_zero this] at yA; omega
  have ys : ∀ i, s N y i = if i = c then 0 else if i ∈ S then s N C a0 else if i ∈ R then β1 else s N z i := fun i => by
    split_ifs with ic iS iR
    · exact h.nothing N y i y0 (by simp [y, ic])
    · exact singles y i (by simp [y, ic, iS]) yA yT
    · exact pairs (lt_of_lt_of_le (Finset.card_pos.2 ⟨i, iR⟩ |>.trans_eq hR) mP) y i (by simp [y, ic, iS, iR]) yA yT
    · refine (h.same (z := z) (c := i) (by simp [y, ic, iS, iR]) ?_ (zT.trans yT.symm) (zA.trans yA.symm)).symm
      by_cases pi : p = i
      · exact ⟨q, fun e => pq (pi.trans e.symm), hq⟩
      · exact ⟨p, pi, hp⟩
  have t := traded (g := s N z) cS cR SR (fun i hi => h.nothing N z i z0 (eS i hi)) (fun i hi => h.nothing N z i z0 (eR i hi)) (s N C a0) β1
  rw [← Finset.sum_congr rfl fun i _ => ys i, h.one N y y0, h.one N z z0, hS, hR] at t
  have hm' : ((z c).length : ℝ) = amt (z c) + 2 * m := by exact_mod_cast hm
  rw [hm']; linarith

/-- the same for places as many as one likes, up to a bound -/
theorem everywhere (M A T : ℕ) : ∃ α β : ℝ, ∀ n, n ≤ M → ∀ x : Runs n, ∑ i, amt (x i) = A → ∑ i, (x i).length = T → (∀ i, ∃ p, (x i).length = amt (x i) + 2 * p) →
    (∃ p q, p ≠ q ∧ comesTo (x p) ≠ 0 ∧ comesTo (x q) ≠ 0) → ∀ c, s n x c = α * amt (x c) + β * (x c).length := by
  classical
  obtain ⟨α, β, k⟩ := h.by_totals (M + T) A T
  refine ⟨α, β, fun n nM x xA xT xp xl c => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, M + T = n + m := Nat.exists_eq_add_of_le (by omega)
  rw [hm] at k
  have x0 : NotAll x := by obtain ⟨p, _, _, hp, _⟩ := xl; exact ⟨p, hp⟩
  have := k (wide m x) ((wide_sum m x amt amt_nil).trans xA) ((wide_sum m x List.length rfl).trans xT) (fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [wide_at]; exact xp i
    · rw [wide_new]; exact ⟨0, by rw [amt_nil]; rfl⟩) (by
    obtain ⟨p, q, pq, hp, hq⟩ := xl
    exact ⟨Fin.castAdd m p, Fin.castAdd m q, fun e => pq (Fin.castAdd_injective n m e), by rwa [wide_at], by rwa [wide_at]⟩) (by
    have : (Finset.univ.map (Fin.natAddEmb n) : Finset (Fin (n + m))) ⊆ Finset.univ.filter fun i => wide m x i = [] := fun i hi => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hi; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, wide_new m x a⟩
    have := Finset.card_le_card this; simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this; omega) (Fin.castAdd m c)
  rwa [h.wider n m x x0 c, wide_at] at this
end Free

/-! ## 4. Spread over two places each -/

/-- each strip of the first half goes to itself and to its partner in the second -/
def spread (a b : G) : Fin (n + n) → Fin (n + n) → G := fun s t =>
  Fin.addCases (fun i => Fin.addCases (fun k => if i = k then a else 0) (fun k => if i = k then -star b else 0) t) (fun i => Fin.addCases (fun k => if i = k then b else 0) (fun k => if i = k then star a else 0) t) s
theorem spread_ok {a b : G} {N : ℕ} (hN : sq a + sq b = N) (p q : Fin (n + n)) : ∑ s, star (spread a b s p) * spread a b s q = if p = q then (N : G) else 0 := by
  have ne : ∀ i k : Fin n, Fin.castAdd n i ≠ Fin.natAdd n k := fun i k e => by have := congrArg Fin.val e; simp at this; have := i.isLt; omega
  have e1 : star a * a + star b * b = (N : G) := by
    have : ((N : ℤ) : G) = (N : G) := by push_cast; rfl
    rw [← this, ← hN]; ext
    · simp [sq, Zsqrtd.re_mul]
    · simp [Zsqrtd.im_mul]; ring
  rw [Fin.sum_univ_add]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) p <;> refine Fin.addCases (fun k => ?_) (fun k => ?_) q
  · simp only [spread, Fin.addCases_left, Fin.addCases_right]
    by_cases ik : i = k
    · subst ik; simp [apply_ite star, e1]
    · simp [apply_ite star, ik, Ne.symm ik]
  · simp only [spread, Fin.addCases_left, Fin.addCases_right, if_neg (ne i k)]
    by_cases ik : i = k
    · subst ik; simp [apply_ite star]; ring
    · simp [apply_ite star, Ne.symm ik]
  · simp only [spread, Fin.addCases_left, Fin.addCases_right, if_neg (ne k i).symm]
    by_cases ik : i = k
    · subst ik; simp [apply_ite star]; ring
    · simp [apply_ite star, Ne.symm ik]
  · simp only [spread, Fin.addCases_left, Fin.addCases_right]
    by_cases ik : i = k
    · subst ik; simp [apply_ite star]; rw [← e1]; ring
    · simp [apply_ite star, ik, Ne.symm ik]

/-- a sum of two parts, neither nothing, for fifty times any number -/
theorem two_parts {K : ℕ} (K0 : 0 < K) : ∃ a b : G, 0 < sq a ∧ 0 < sq b ∧ sq a + sq b = (50 * K : ℕ) := by
  obtain ⟨e, f, g, k, hK⟩ := Nat.sum_four_squares (2 * K)
  have hK' : (e : ℤ) ^ 2 + (f : ℤ) ^ 2 + (g : ℤ) ^ 2 + (k : ℤ) ^ 2 = 2 * K := by exact_mod_cast hK
  have K0' : (0 : ℤ) < K := by exact_mod_cast K0
  by_cases A : (e : ℤ) ^ 2 + (f : ℤ) ^ 2 = 0
  · refine ⟨⟨3 * g, 3 * k⟩, ⟨4 * g, 4 * k⟩, ?_, ?_, ?_⟩ <;> simp only [sq] <;> push_cast <;> nlinarith
  by_cases B : (g : ℤ) ^ 2 + (k : ℤ) ^ 2 = 0
  · refine ⟨⟨3 * e, 3 * f⟩, ⟨4 * e, 4 * f⟩, ?_, ?_, ?_⟩ <;> simp only [sq] <;> push_cast <;> nlinarith
  have A' : 0 < (e : ℤ) ^ 2 + (f : ℤ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm A)
  have B' : 0 < (g : ℤ) ^ 2 + (k : ℤ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm B)
  refine ⟨⟨5 * e, 5 * f⟩, ⟨5 * g, 5 * k⟩, ?_, ?_, ?_⟩ <;> simp only [sq] <;> push_cast <;> nlinarith

theorem amt_of {l r : List (Bool × Bool)} {z : ℂ} {k : ℕ} (e : comesTo l = z * comesTo r) (hz : normSq z = k) : amt l = k * amt r := by
  have := amt_is l; rw [e, map_mul, amt_is r, hz] at this
  have : ((amt l : ℕ) : ℝ) = ((k * amt r : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this
theorem swell_amt (a j : ℕ) (x : Runs n) (i : Fin n) : amt (allOf (swell n a j) x i) = a * a * amt (x i) :=
  amt_of (z := (a : ℂ)) (by rw [comesTo_allOf, swell_does]) (by simp)
theorem as_many (F : List (Doing n)) (x : Runs n) : ∑ i, (allOf F x i).length = F.length * ∑ i, (x i).length := by
  simp only [moments_of]
  induction F with
  | nil => simp
  | cons P F ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, List.length_cons]; rw [ih, Equiv.sum_comp P.src (fun s => (x s).length)]; ring

/-- what the spreading leaves of a run that has been in the first half only -/
theorem spread_does (a b : G) {w : Runs (n + n)} (up : ∀ i, w (Fin.natAdd n i) = []) (i : Fin n) :
    amt (allOf (pattern (spread a b)) w (Fin.castAdd n i)) = 4 * (sq a).toNat * amt (w (Fin.castAdd n i)) ∧ amt (allOf (pattern (spread a b)) w (Fin.natAdd n i)) = 4 * (sq b).toNat * amt (w (Fin.castAdd n i)) := by
  have nil : comesTo ([] : List (Bool × Bool)) = 0 := by simp [comesTo]
  have q : ∀ z : G, normSq (2 * num z) = ((4 * (sq z).toNat : ℕ) : ℝ) := fun z => by
    have : (((sq z).toNat : ℤ) : ℝ) = sq z := by rw [Int.toNat_of_nonneg (sq_nonneg' _)]
    rw [map_mul, normSq_num]; push_cast at this ⊢; rw [this]; norm_num [normSq_apply]
  constructor
  · refine amt_of (z := 2 * num a) ?_ (q a)
    rw [comesTo_allOf, pattern_does, Fin.sum_univ_add]
    simp only [spread, Fin.addCases_left, Fin.addCases_right, up, nil, mul_zero, Finset.sum_const_zero, add_zero, apply_ite num, num_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
  · refine amt_of (z := 2 * num b) ?_ (q b)
    rw [comesTo_allOf, pattern_does, Fin.sum_univ_add]
    simp only [spread, Fin.addCases_left, Fin.addCases_right, up, nil, mul_zero, Finset.sum_const_zero, add_zero, apply_ite num, num_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring

/-! ## 5. One number -/

/-- the run by which the number is read off: two single moments, and at a third place two that cancel -/
def sample : Runs 3 := ![single, single, pair]

section Main
variable {s : ∀ n, Runs n → Fin n → ℝ} (h : Free s) (apart : ∀ n, ApartW (a := n) (b := 2) (s (n * 2))) (noted : ∀ n, NotedW (s n) (s (n * 2)))
include h apart noted

/-- **One number is left, and it's the same for every run of every occupant.** Leave out the mirror and the round. Then how often it's found at a place is `u` parts the square of what the place comes to, out of all the squares, and `1 - u` parts its moments, out of all the moments -/
theorem one_number {x : Runs n} (x0 : NotAll x) (c : Fin n) : s n x c = partly (1 - 2 * s 3 sample 2) x c := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ i, amt (x i) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i, (x i).length := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := id x0
  have K0 : 0 < K := by rw [hK]; exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ k, Nat.pos_of_ne_zero fun e => hk (amt_zero.1 e)⟩
  have T0 : 0 < T := by rw [hT]; exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, Finset.mem_univ k, List.length_pos_iff.2 fun e => hk (by rw [e]; simp [comesTo])⟩
  obtain ⟨a, b, a0, b0, ab⟩ := two_parts K0
  obtain ⟨F, hF⟩ : ∃ F, F = pattern (spread (n := n) a b) := ⟨_, rfl⟩
  have lost : NothingLost F := by rw [hF]; exact pattern_loses_nothing (by omega) (spread_ok ab)
  obtain ⟨L, hL⟩ : ∃ L, L = F.length := ⟨_, rfl⟩
  have ab' : (sq a).toNat + (sq b).toNat = 50 * K := by omega
  -- taking note of whether it's at `c`
  obtain ⟨w, hw⟩ : ∃ w, w = noting (Fin.castAdd n c) (wide n x) := ⟨_, rfl⟩
  have w0 : NotAll w := by
    refine ⟨two (a := n + n) (b := 2) (Fin.castAdd n k) (noteOf (Fin.castAdd n c) (Fin.castAdd n k)), ?_⟩
    rw [hw]; simp only [noting, first_two, second_two, if_true, wide_at]; exact hk
  have col : ∀ i j, column (a := n + n) (b := 2) w j i = if j = noteOf (Fin.castAdd n c) i then wide n x i else [] := fun i j => by rw [hw]; simp only [column, noting, first_two, second_two]
  have up : ∀ j i, column (a := n + n) (b := 2) w j (Fin.natAdd n i) = [] := fun j i => by rw [col, wide_new, ite_self]
  have low : ∀ j i, column (a := n + n) (b := 2) w j (Fin.castAdd n i) = if j = noteOf (Fin.castAdd n c) (Fin.castAdd n i) then x i else [] := fun j i => by rw [col, wide_at]
  -- the first is spread
  obtain ⟨y, hy⟩ : ∃ y, y = allOf (F.map (toFirst 2)) w := ⟨_, rfl⟩
  have y0 : NotAll y := by rw [hy]; exact still_there (first_loses_nothing (b := 2) lost) w0
  have yc : ∀ i j, y (two i j) = allOf F (column (a := n + n) (b := 2) w j) i := fun i j => by rw [hy, first_does]
  have ya : ∀ j, ∑ i, amt (y (two i j)) = 200 * K * ∑ i, amt (column (a := n + n) (b := 2) w j (Fin.castAdd n i)) := fun j => by
    simp only [yc, hF]; rw [Fin.sum_univ_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(spread_does a b (up j) i).1, (spread_does a b (up j) i).2, ← add_mul, ← mul_add, ab']; ring
  have yl : ∀ j, ∑ i, (y (two i j)).length = L * ∑ i, (column (a := n + n) (b := 2) w j (Fin.castAdd n i)).length := fun j => by
    simp only [yc]; rw [as_many, ← hL, Fin.sum_univ_add]; simp only [up, List.length_nil, Finset.sum_const_zero, add_zero]
  have both : ∀ f : List (Bool × Bool) → ℕ, f [] = 0 → ∑ j : Fin 2, ∑ i, f (column (a := n + n) (b := 2) w j (Fin.castAdd n i)) = ∑ i, f (x i) := fun f f0 => by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [low, apply_ite f, f0, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have one' : ∀ f : List (Bool × Bool) → ℕ, f [] = 0 → ∑ i, f (column (a := n + n) (b := 2) w 1 (Fin.castAdd n i)) = f (x c) := fun f f0 => by
    rw [Finset.sum_eq_single c (fun i _ ic => by rw [low]; simp [noteOf, ic, f0]) (by simp), low]; simp [noteOf]
  have yA : ∑ i, amt (y i) = 200 * K * K := by rw [all_pairs]; simp only [ya]; rw [← Finset.mul_sum, both amt amt_nil, ← hK]
  have yT : ∑ i, (y i).length = L * T := by rw [all_pairs]; simp only [yl]; rw [← Finset.mul_sum, both List.length rfl, ← hT]
  have L0 : 0 < L := by
    by_contra e
    obtain ⟨i, hi⟩ := y0
    have := (Finset.sum_eq_zero_iff.1 (yT.trans (by rw [show L = 0 by omega, Nat.zero_mul]))) i (Finset.mem_univ i)
    exact hi (by rw [List.length_eq_zero_iff.1 this]; simp [comesTo])
  -- both are swelled to the same totals
  obtain ⟨t, ht⟩ : ∃ t, t = 200 * K * K + 10 * K + 1 := ⟨_, rfl⟩
  have big : t ≤ t * (L * T) := Nat.le_mul_of_pos_right t (Nat.mul_pos L0 T0)
  obtain ⟨z, hz⟩ : ∃ z, z = allOf (swell ((n + n) * 2) 2 (4 * t - 1)) y := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = allOf (swell 3 (20 * K) (t * (L * T) - 10 * K)) sample := ⟨_, rfl⟩
  have za : ∀ i, amt (z i) = 4 * amt (y i) := fun i => by rw [hz, swell_amt]
  have zl : ∀ i, (z i).length = 8 * t * (y i).length := fun i => by rw [hz, swell_long]; congr 1; omega
  have ra : ∀ i, amt (r i) = 400 * K * K * amt (sample i) := fun i => by rw [hr, swell_amt]; ring
  have rl : ∀ i, (r i).length = 2 * (t * (L * T)) * (sample i).length := fun i => by rw [hr, swell_long]; congr 1; omega
  have s0 : comesTo single ≠ 0 := fun e => by have := amt_zero.2 e; rw [amt_single] at this; omega
  obtain ⟨α, β, all⟩ := h.everywhere ((n + n) * 2 + 3) (800 * K * K) (8 * t * (L * T))
  have fz := all _ (by omega) z (by simp only [za]; rw [← Finset.mul_sum, yA]; ring) (by simp only [zl]; rw [← Finset.mul_sum, yT]) (fun i => by
      rcases Nat.eq_zero_or_pos (y i).length with e | e
      · exact ⟨0, by rw [zl, za, e, List.length_eq_zero_iff.1 e, amt_nil]; simp⟩
      · have le : amt (y i) ≤ 200 * K * K := by rw [← yA]; exact Finset.single_le_sum (f := fun i => amt (y i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have : t ≤ t * (y i).length := Nat.le_mul_of_pos_right t e
        refine ⟨4 * (t * (y i).length) - 2 * amt (y i), ?_⟩
        rw [zl, za, Nat.mul_assoc]; omega) (by
      have live : ∀ i, amt (y i) ≠ 0 → comesTo (z i) ≠ 0 := fun i hi e => hi (by have := amt_zero.2 e; rw [za] at this; omega)
      have ak : amt (x k) ≠ 0 := fun e => hk (amt_zero.1 e)
      let j := noteOf (Fin.castAdd n c) (Fin.castAdd n k)
      refine ⟨two (Fin.castAdd n k) j, two (Fin.natAdd n k) j, fun e => ?_, live _ ?_, live _ ?_⟩
      · have e' : Fin.castAdd n k = Fin.natAdd n k := by simpa using congrArg (firstOf (a := n + n) (b := 2)) e
        have := congrArg Fin.val e'; simp at this; have := k.isLt; omega
      · rw [yc, hF, (spread_does a b (up j) k).1, low, if_pos rfl]; exact Nat.mul_ne_zero (by omega) ak
      · rw [yc, hF, (spread_does a b (up j) k).2, low, if_pos rfl]; exact Nat.mul_ne_zero (by omega) ak)
  have r1 : ∑ i, amt (r i) = 800 * K * K := by simp only [ra]; rw [← Finset.mul_sum, Fin.sum_univ_three]; simp only [sample, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, amt_single, amt_pair]; ring
  have r2 : ∑ i, (r i).length = 8 * t * (L * T) := by simp only [rl]; rw [← Finset.mul_sum, Fin.sum_univ_three]; simp [sample]; ring
  have rn : ∀ i, comesTo (sample i) ≠ 0 → comesTo (r i) ≠ 0 := fun i hi e => by
    have := amt_zero.2 e; rw [ra] at this
    exact Nat.mul_ne_zero (by positivity) (fun e => hi (amt_zero.1 e)) this
  have fr := all 3 (by omega) r r1 r2 (fun i => by
      rw [rl, ra]
      fin_cases i <;> simp only [sample, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, amt_single, amt_pair, List.length_cons, List.length_nil]
      · exact ⟨t * (L * T) - 200 * K * K, by rw [Nat.mul_sub]; have : 400 * K * K = 2 * (200 * K * K) := by ring
                                             omega⟩
      · exact ⟨t * (L * T) - 200 * K * K, by rw [Nat.mul_sub]; have : 400 * K * K = 2 * (200 * K * K) := by ring
                                             omega⟩
      · exact ⟨2 * (t * (L * T)), by ring⟩) ⟨0, 1, by decide, rn 0 (by simpa [sample] using s0), rn 1 (by simpa [sample] using s0)⟩
  have q0 : NotAll sample := ⟨0, by simpa [sample] using s0⟩
  have rs : ∀ i, s 3 r i = s 3 sample i := fun i => by rw [hr]; exact h.elsewhere 3 _ i (swell_lossless (by omega)) (fun P hP => by rw [swell_stays P hP]; rfl) _ q0
  -- what the two say of the two numbers
  have g := (rs 2).symm.trans (fr 2)
  rw [ra, rl, show amt (sample 2) = 0 from amt_pair, show (sample 2).length = 2 from rfl] at g
  have o := h.one 3 r (by obtain ⟨p, hp⟩ := q0; exact ⟨p, rn p hp⟩)
  rw [Finset.sum_congr rfl fun i _ => fr i, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, r1, r2] at o
  -- and of what is asked
  have e1 : s n x c = ∑ i, s ((n + n) * 2) z (two i 1) := by
    rw [← h.wider n n x x0 c, ← noted (n + n) (Fin.castAdd n c) (wide n x) (wide_left n x0), ← hw, ← apart (n + n) F lost w w0 1, ← hy]
    exact Finset.sum_congr rfl fun i _ => by rw [hz]; exact (h.elsewhere _ _ _ (swell_lossless (by omega)) (fun P hP => by rw [swell_stays P hP]; rfl) y y0).symm
  have e2 : ∑ i, (amt (z (two i 1)) : ℝ) = 800 * K * amt (x c) := by
    have : ∑ i, amt (z (two (a := n + n) (b := 2) i 1)) = 800 * K * amt (x c) := by simp only [za]; rw [← Finset.mul_sum, ya, one' amt amt_nil]; ring
    exact_mod_cast this
  have e3 : ∑ i, ((z (two i 1)).length : ℝ) = 8 * t * L * (x c).length := by
    have : ∑ i, (z (two (a := n + n) (b := 2) i 1)).length = 8 * t * L * (x c).length := by simp only [zl]; rw [← Finset.mul_sum, yl, one' List.length rfl]; ring
    exact_mod_cast this
  rw [e1, Finset.sum_congr rfl fun i _ => fz _, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e2, e3]
  have K1 : (K : ℝ) ≠ 0 := by positivity
  have T1 : (T : ℝ) ≠ 0 := by positivity
  have sh : shares x c = amt (x c) / K := by
    unfold shares; simp only [amt_is]; rw [← Finset.mul_sum, ← Nat.cast_sum, ← hK]; exact mul_div_mul_left _ _ two_ne_zero
  have g' : s 3 sample 2 = β * (4 * t * (L * T)) := by rw [g]; push_cast; ring
  unfold partly balls; rw [sh, ← hT, g']
  push_cast at o ⊢
  field_simp
  linear_combination ((T : ℝ) * amt (x c)) * o
end Main

/-! ## 6. On the other road the one number doesn't hold the rest -/

/-- `k` pairs that cancel, one after another -/
def pairsOf : ℕ → List (Bool × Bool)
  | 0 => []
  | k + 1 => pair ++ pairsOf k
theorem pairsOf_is (k : ℕ) : comesTo (pairsOf k) = 0 ∧ (pairsOf k).length = 2 * k := by
  induction k with
  | zero => simp [pairsOf, comesTo]
  | succ k ih =>
    refine ⟨?_, by rw [pairsOf, List.length_append, ih.2]; simp; ring⟩
    have : comesTo (pair ++ pairsOf k) = comesTo pair + comesTo (pairsOf k) := by simp [comesTo]; ring
    rw [pairsOf, this, ih.1, amt_zero.1 amt_pair, add_zero]

/-- **There, however near `v` is to one,** some run has all of its square at one place and is found there as seldom as one likes. The rules of `OneNumberLeft` hold for it all the same -/
theorem on_the_other_road {v : ℝ} (v0 : 0 ≤ v) (v1 : v < 1) {δ : ℝ} (δ0 : 0 < δ) :
    Kept (by_ (n := 2) (mix v)) ∧ ∃ x : Runs 2, shares x 0 = 1 ∧ by_ (mix v) x 0 < δ := by
  refine ⟨any_mix_keeps_them v0 v1.le, ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * (1 - v) * δ))
  have w0 : 0 < 1 - v := by linarith
  refine ⟨![single, pairsOf k], ?_, ?_⟩
  · unfold shares; rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, (pairsOf_is k).1, map_zero, add_zero]
    exact div_self (by rw [one_is]; norm_num)
  · unfold by_; rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mix_one]
    have : mix v (pairsOf k) = 2 * (1 - v) * k := by unfold mix; rw [(pairsOf_is k).1, (pairsOf_is k).2]; simp; ring
    rw [this, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hk
    nlinarith

end Minimal.Stages.Own.Two.Drift
#print axioms Minimal.Stages.Own.Two.Drift.Free.same
#print axioms Minimal.Stages.Own.Two.Drift.Free.by_totals
#print axioms Minimal.Stages.Own.Two.Drift.one_number
#print axioms Minimal.Stages.Own.Two.Drift.on_the_other_road
