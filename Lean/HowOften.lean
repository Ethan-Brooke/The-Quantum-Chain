/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalSquare
import MinimalPage
import Mathlib.Algebra.BigOperators.Fin

/-!
**How often an answer comes, on the small page.**
Some runs are merged, the question is "which ring?", and one ring is the answer. Give each ring a number: how often it is the answer. Three things are asked of the numbers. Then each is the ring's share, and it can be nothing else.
No bill, no square and no list of allowed measurements is named in the three.
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder

namespace Minimal

open Simple (Bits turn Step step steps score self done zs z val Ms Joined share ρ A)

variable {n : ℕ} {m : ℕ → ℕ} (σ : ∀ n, Fin (m n) → Equiv.Perm (Fin n))

/-- one answer comes: the numbers are not less than nought and add to one -/
def One (W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ) : Prop := ∀ n (H : List (Bits n)), self H ≠ 0 → (∀ r, 0 ≤ W n H r) ∧ ∑ r, W n H r = 1

/-- runs that make no record and leave ring `r` as it reads do not change how often it answers -/
def Elsewhere (W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ) : Prop :=
  ∀ n (S : List (List (Step n (m n)))) (c : ℕ) (H : List (Bits n)) r, 1 ≤ c → KeepsTheTable σ S c → Leaves σ S c r → W n (done (σ n) S H) r = W n H r

/-- nor does one ring more, wherever it stands, with nothing left on it -/
def Room (W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ) : Prop :=
  ∀ n (i : Fin (n + 1)) (G : List (Bits (n + 1))) (H : List (Bits n)), (∀ r, ReadsAs 1 (atRing (i.succAbove r) G) (atRing r H)) → ReadsAs 1 (atRing i G) [] → ∀ r, W (n + 1) G (i.succAbove r) = W n H r

/-- **How often each ring is the answer.** `W n H r`: the heap `H` stands on `n` rings, it is asked which ring, and the answer is `r`. Three rules, and no more -/
structure HowOften (W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ) : Prop where
  one : One W
  elsewhere : Elsewhere σ W
  room : Room W

/-! ## 1. On numbers in place of heaps -/

theorem reads_of_num (c : ℕ) (H G : List (Bits n)) (e : ∀ r, zs H r = c * zs G r) : ReadsAs c H G := fun E => by
  have : (cross2 E H : ℝ) = c * cross2 E G := by
    rw [cross_is, cross_is, show zs H = (c : ℂ) • zs G from funext fun r => e r, dotProduct_smul, smul_eq_mul, show (c : ℂ) = ((c : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; ring
  exact_mod_cast this

theorem num_of_reads (c : ℕ) (H G : List (Bits n)) (h : ReadsAs c H G) : ∀ r, zs H r = c * zs G r := by
  have key : ∀ (w : Fin n → GaussianInt), (star (fun r => 2 * (w r : ℂ)) ⬝ᵥ zs H).re = (star (fun r => 2 * (w r : ℂ)) ⬝ᵥ ((c : ℂ) • zs G)).re := fun w => by
    obtain ⟨E, hE⟩ := Simple.every_number w
    have := congrArg (Int.cast (R := ℝ)) (h E)
    push_cast at this
    rw [cross_is, cross_is, hE] at this
    rw [dotProduct_smul, smul_eq_mul, show (c : ℂ) = ((c : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; linarith
  intro r
  have pick : ∀ (g : GaussianInt) (v : Fin n → ℂ), star (fun s => 2 * ((Pi.single r g : Fin n → GaussianInt) s : ℂ)) ⬝ᵥ v = star (2 * (g : ℂ)) * v r := fun g v => by
    rw [dotProduct, Finset.sum_eq_single r (fun s _ hs => by simp [hs]) (by simp)]; simp
  have a := key (Pi.single r 1); have b := key (Pi.single r ⟨0, 1⟩)
  rw [pick, pick] at a b
  apply Complex.ext
  · simpa using a
  · simpa [GaussianInt.toComplex_def] using b

/-- how large a row of whole Gaussian numbers is -/
def size (v : Fin n → GaussianInt) : ℤ := ∑ r, (v r).norm

/-- a heap whose numbers are twice these -/
noncomputable def heap (v : Fin n → GaussianInt) : List (Bits n) := (Simple.every_number v).choose
theorem heap_num (v : Fin n → GaussianInt) (r : Fin n) : zs (heap v) r = 2 * (v r : ℂ) := congrFun (Simple.every_number v).choose_spec r

theorem normSq_g (g : GaussianInt) : normSq (g : ℂ) = (g.norm : ℝ) := (GaussianInt.intCast_real_norm g).symm

theorem heap_self (v : Fin n → GaussianInt) : (self (heap v) : ℝ) = 2 * size v := by
  rw [self_sum, size]; push_cast; rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [heap_num, normSq_mul, normSq_g]; norm_num; ring

namespace HowOften
variable {σ} {W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ} (h : HowOften σ W) (hσ : ∀ n, Joined (σ n))
include h

theorem sum_one (v : Fin n → GaussianInt) (hv : size v ≠ 0) : (∀ r, 0 ≤ W n (heap v) r) ∧ ∑ r, W n (heap v) r = 1 := h.one n _ fun e => hv (by
  have := heap_self v; rw [e] at this; push_cast at this
  have : (size v : ℝ) = 0 := by linarith
  exact_mod_cast this)

/-- a heap gone through again and again is answered as it was -/
theorem again (H : List (Bits n)) (c : ℕ) (hc : 1 ≤ c) : W n (done (σ n) (List.replicate c []) H) = W n H := by
  have M : Ms (σ n) (List.replicate c []) = (c : ℂ) • 1 := by simp [Ms, Simple.M, Nat.cast_smul_eq_nsmul]
  have num : ∀ H r, zs (done (σ n) (List.replicate c []) H) r = c * zs H r := fun H r => by rw [Simple.done_is, M, smul_mulVec, one_mulVec]; rfl
  funext r
  refine h.elsewhere n _ c H r hc (fun E G => ?_) fun G => reads_of_num _ _ _ fun a => by rw [Subsingleton.elim a 0, atRing_num, atRing_num, num]
  have : (cross2 (done (σ n) (List.replicate c []) E) (done (σ n) (List.replicate c []) G) : ℝ) = c * c * cross2 E G := by
    have e : ∀ H, zs (done (σ n) (List.replicate c []) H) = (c : ℂ) • zs H := fun H => funext fun r => num H r
    rw [cross_is, cross_is, e, e, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, star_def, conj_natCast, ← mul_assoc, show (c : ℂ) * c = ((c * c : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; ring
  exact_mod_cast this

/-- **what no test tells apart is answered alike.** This need not be asked. It follows -/
theorem alike (c : ℕ) (H G : List (Bits n)) (hc : 1 ≤ c) (a : ReadsAs c H G) : W n H = W n G := by
  choose v hv using whole H
  have rd := num_of_reads c H G a
  have same : ∀ K : List (Bits n), (∀ r, zs K r = 2 * zs H r) → W n K = fun r => W (n + 1) (heap ((Fin.last n).insertNth (α := fun _ => GaussianInt) 0 v)) ((Fin.last n).succAbove r) := fun K hK => by
    funext r
    refine (h.room n (Fin.last n) _ K (fun s => reads_of_num _ _ _ fun a => ?_) (reads_of_num _ _ _ fun a => ?_) r).symm
    · rw [Subsingleton.elim a 0, atRing_num, atRing_num, heap_num, hK, hv, Fin.insertNth_apply_succAbove]; simp
    · rw [Subsingleton.elim a 0, atRing_num, heap_num, Fin.insertNth_apply_same]; simp [zs]
  have num : ∀ (c : ℕ) H r, zs (done (σ n) (List.replicate c []) H) r = c * zs H r := fun c H r => by
    rw [Simple.done_is, show Ms (σ n) (List.replicate c []) = (c : ℂ) • 1 by simp [Ms, Simple.M, Nat.cast_smul_eq_nsmul], smul_mulVec, one_mulVec]; rfl
  rw [← h.again H 2 (by norm_num), ← h.again G (2 * c) (by omega), same _ fun r => by rw [num]; push_cast; rfl, same _ fun r => by rw [num, rd]; push_cast; ring]

/-- a heap is answered as the heap of its own numbers is -/
theorem as_numbers (H : List (Bits n)) (v : Fin n → GaussianInt) (c : ℕ) (hc : 1 ≤ c) (e : ∀ r, (v r : ℂ) = c * zs H r) : W n (heap v) = W n H :=
  h.alike (2 * c) _ _ (by omega) (reads_of_num _ _ _ fun r => by rw [heap_num, e]; push_cast; ring)

include hσ in
/-- **a ring's how often goes by its own number and the size of the whole** -/
theorem by_its_own (v v' : Fin n → GaussianInt) (r : Fin n) (e : v r = v' r) (s : size v = size v') : W n (heap v) r = W n (heap v') r := by
  have se : self (heap v) = self (heap v') := by
    have a := heap_self v; have b := heap_self v'; rw [s] at a; exact_mod_cast a.trans b.symm
  obtain ⟨S, c, hc, h1, h2, h3⟩ := carried σ (hσ n) (heap v) (heap v') se
  rw [← h.elsewhere n S c (heap v) r hc h1 (h3 r (by rw [heap_num, heap_num, e])), h.alike c _ _ hc h2]

/-- an empty ring put in anywhere changes nothing -/
theorem with_room (i : Fin (n + 1)) (v : Fin n → GaussianInt) (r : Fin n) : W (n + 1) (heap (i.insertNth 0 v)) (i.succAbove r) = W n (heap v) r := by
  refine h.room n i _ _ (fun s => reads_of_num _ _ _ fun a => ?_) (reads_of_num _ _ _ fun a => ?_) r
  · rw [Subsingleton.elim a 0, atRing_num, atRing_num, heap_num, heap_num]; simp
  · rw [Subsingleton.elim a 0, atRing_num, heap_num]; simp [zs]

/-- **where nothing is left, nothing comes** -/
theorem nothing_there (v : Fin n → GaussianInt) (hv : size v ≠ 0) (i : Fin n) (e : v i = 0) : W n (heap v) i = 0 := by
  obtain _ | n := n
  · exact i.elim0
  have back : i.insertNth 0 (fun r => v (i.succAbove r)) = v := by
    rw [← e]; exact Fin.insertNth_self_removeNth i v
  have s : size (fun r => v (i.succAbove r)) = size v := by
    rw [size, size, Fin.sum_univ_succAbove _ i, e]; simp
  have a := (h.sum_one v hv).2
  have b := (h.sum_one (fun r => v (i.succAbove r)) (by rw [s]; exact hv)).2
  rw [Fin.sum_univ_succAbove _ i] at a
  have c : ∀ r, W (n + 1) (heap v) (i.succAbove r) = W n (heap fun r => v (i.succAbove r)) r := fun r => by rw [← h.with_room i, back]
  simp only [c, b] at a; linarith

end HowOften

/-! ## 2. Two rings at a time -/

/-- `a` on ring `r`, `b` on ring `s`, one on each ring of `P`, and nothing on the rest -/
def fill (r s : Fin n) (a b : GaussianInt) (P : Finset (Fin n)) : Fin n → GaussianInt := fun t => if t = r then a else if t = s then b else if t ∈ P then 1 else 0

theorem sum_fill {M : Type} [AddCommMonoid M] {r s : Fin n} {P : Finset (Fin n)} (rs : r ≠ s) (rP : r ∉ P) (sP : s ∉ P) (φ : Fin n → M) (h : ∀ t, t ≠ r → t ≠ s → t ∉ P → φ t = 0) :
    ∑ t, φ t = φ r + (φ s + ∑ t ∈ P, φ t) := by
  rw [← Finset.sum_subset (Finset.subset_univ (insert r (insert s P))) fun t _ ht => by
    simp only [Finset.mem_insert, not_or] at ht; exact h t ht.1 ht.2.1 ht.2.2]
  rw [Finset.sum_insert (by simp [rs, rP]), Finset.sum_insert sP]

/-- there is room for so many ones beside two rings -/
theorem room_for (k : ℕ) (hn : k + 2 ≤ n) (r s : Fin n) : ∃ P : Finset (Fin n), r ∉ P ∧ s ∉ P ∧ P.card = k := by
  have : k ≤ ({r, s}ᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Fintype.card_fin]; have := Finset.card_le_two (a := r) (b := s); omega
  obtain ⟨P, hP, e⟩ := Finset.exists_subset_card_eq this
  exact ⟨P, fun x => by simpa using hP x, fun x => by simpa using hP x, e⟩

theorem another (hn : 2 ≤ n) (r : Fin n) : ∃ s, r ≠ s := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨s, h⟩ := exists_ne r; exact ⟨s, h.symm⟩

theorem norm0 : (0 : GaussianInt).norm = 0 := Zsqrtd.norm_zero
theorem norm1 : (1 : GaussianInt).norm = 1 := Zsqrtd.norm_one

section
variable {r s : Fin n} {a b : GaussianInt} {P : Finset (Fin n)}
theorem fill_r : fill r s a b P r = a := by simp [fill]
theorem fill_s (rs : r ≠ s) : fill r s a b P s = b := by simp [fill, rs.symm]
theorem fill_P (rP : r ∉ P) (sP : s ∉ P) {t : Fin n} (ht : t ∈ P) : fill r s a b P t = 1 := by
  have h1 : t ≠ r := fun e => rP (e ▸ ht)
  have h2 : t ≠ s := fun e => sP (e ▸ ht)
  simp [fill, h1, h2, ht]
theorem fill_0 {t : Fin n} (h1 : t ≠ r) (h2 : t ≠ s) (h3 : t ∉ P) : fill r s a b P t = 0 := by simp [fill, h1, h2, h3]
theorem fill_size (rs : r ≠ s) (rP : r ∉ P) (sP : s ∉ P) : size (fill r s a b P) = a.norm + b.norm + P.card := by
  rw [size, sum_fill rs rP sP _ fun t h1 h2 h3 => by rw [fill_0 h1 h2 h3, norm0], fill_r, fill_s rs, Finset.sum_congr rfl fun t ht => by rw [fill_P rP sP ht, norm1]]; simp [add_assoc]
end

namespace HowOften
variable {σ} {W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ} (h : HowOften σ W) (hσ : ∀ n, Joined (σ n)) {T : ℕ}

/-- what a ring's how often is, at a whole of size `T`, when its number is `g` -/
noncomputable def f (W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ) (T : ℕ) (r : Fin n) (g : GaussianInt) : ℝ := open Classical in
  if e : ∃ v : Fin n → GaussianInt, v r = g ∧ size v = T then W n (heap e.choose) r else 0

include h hσ

theorem f_is (v : Fin n → GaussianInt) (s : size v = T) (r : Fin n) : W n (heap v) r = f W T r (v r) := by
  have e : ∃ u : Fin n → GaussianInt, u r = v r ∧ size u = T := ⟨v, rfl, s⟩
  rw [f, dif_pos e]; exact h.by_its_own hσ _ _ r e.choose_spec.1.symm (s.trans e.choose_spec.2.symm)

/-- all the how oftens of such a row add to one -/
theorem fill_one (hT : 0 < T) {r s : Fin n} {a b : GaussianInt} {P : Finset (Fin n)} (rs : r ≠ s) (rP : r ∉ P) (sP : s ∉ P) (sz : a.norm + b.norm + P.card = T) :
    f W T r a + (f W T s b + ∑ t ∈ P, f W T t 1) = 1 := by
  have z : size (fill r s a b P) = T := (fill_size rs rP sP).trans sz
  have z0 : size (fill r s a b P) ≠ 0 := by rw [z]; exact_mod_cast hT.ne'
  have one := (h.sum_one _ z0).2
  rw [sum_fill rs rP sP _ fun t h1 h2 h3 => h.nothing_there _ z0 t (fill_0 h1 h2 h3), h.f_is hσ _ z, h.f_is hσ _ z, fill_r, fill_s rs,
    Finset.sum_congr rfl fun t ht => by rw [h.f_is hσ _ z, fill_P rP sP ht]] at one
  exact one

/-- **what two rings have between them goes by their size together** -/
theorem two_rings_share (hT : 0 < T) (hn : T + 2 ≤ n) {r s : Fin n} (rs : r ≠ s) (a b a' b' : GaussianInt) (e : a.norm + b.norm = a'.norm + b'.norm) (le : a.norm + b.norm ≤ T) :
    f W T r a + f W T s b = f W T r a' + f W T s b' := by
  have na := GaussianInt.norm_nonneg a; have nb := GaussianInt.norm_nonneg b
  obtain ⟨P, rP, sP, c⟩ := room_for (T - (a.norm + b.norm).toNat) (by omega) r s
  have c' : (P.card : ℤ) = T - (a.norm + b.norm) := by rw [c]; omega
  have x := h.fill_one hσ hT rs rP sP (a := a) (b := b) (by linarith)
  have y := h.fill_one hσ hT rs rP sP (a := a') (b := b') (by linarith)
  linarith

theorem f_zero (hT : 0 < T) (hn : T + 2 ≤ n) (r : Fin n) : f W T r 0 = 0 := by
  obtain ⟨s, rs⟩ := another (by omega) r
  obtain ⟨P, rP, sP, c⟩ := room_for T hn r s
  have z : size (fill r s 0 0 P) = T := by rw [fill_size rs rP sP, norm0, c]; simp
  have := h.nothing_there (fill r s 0 0 P) (by rw [z]; exact_mod_cast hT.ne') r fill_r
  rwa [h.f_is hσ _ z, fill_r] at this

/-- it does not go by which ring it is, and by a number only through its size -/
theorem by_size (hT : 0 < T) (hn : T + 2 ≤ n) (r s : Fin n) (a b : GaussianInt) (e : a.norm = b.norm) (le : a.norm ≤ T) : f W T r a = f W T s b := by
  have other : ∀ (r s : Fin n), r ≠ s → ∀ a b : GaussianInt, a.norm = b.norm → a.norm ≤ T → f W T r a = f W T s b := fun r s rs a b e le => by
    have := h.two_rings_share hσ hT hn rs a 0 0 b (by rw [norm0, e]; ring) (by rw [norm0]; linarith)
    rw [h.f_zero hσ hT hn, h.f_zero hσ hT hn] at this; linarith
  by_cases rs : r = s
  · subst rs
    obtain ⟨p, rp⟩ := another (by omega) r
    exact (other r p rp a a rfl le).trans (other p r rp.symm a b e le)
  · exact other r s rs a b e le

/-- **a ring with no more than half of the whole comes by its size** -/
theorem small_ones (T0 : 0 < T) (hn : T + 2 ≤ n) (r : Fin n) (g : GaussianInt) (le : 2 * g.norm ≤ T) : f W T r g = g.norm * f W T r 1 := by
  obtain ⟨s, rs⟩ := another (by omega) r
  have nx : ∀ x : ℤ, (⟨x, 0⟩ : GaussianInt).norm = x * x := fun x => by rw [Zsqrtd.norm_def]; ring
  have split : ∀ x y : ℤ, x * x + y * y ≤ T → f W T r ⟨x, y⟩ = f W T r ⟨x, 0⟩ + f W T r ⟨y, 0⟩ := fun x y hxy => by
    have := h.two_rings_share hσ T0 hn rs ⟨x, y⟩ 0 ⟨x, 0⟩ ⟨y, 0⟩ (by rw [nx, nx, norm0, Zsqrtd.norm_def]; ring) (by rw [norm0, Zsqrtd.norm_def]; linarith)
    rw [h.f_zero hσ T0 hn, add_zero] at this
    rw [this, h.by_size hσ T0 hn s r ⟨y, 0⟩ ⟨y, 0⟩ rfl (by rw [nx]; nlinarith [mul_self_nonneg x])]
  -- the squares, two at a time
  have sq : ∀ x : ℕ, (2 * ((x : ℤ) * x) ≤ T → f W T r ⟨x, 0⟩ = ((x : ℝ) * x) * f W T r 1) ∧ (2 * (((x : ℤ) + 1) * (x + 1)) ≤ T → f W T r ⟨x + 1, 0⟩ = (((x : ℝ) + 1) * (x + 1)) * f W T r 1) := fun x => by
    induction x with
    | zero =>
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · rw [show (⟨((0 : ℕ) : ℤ), 0⟩ : GaussianInt) = 0 from rfl, h.f_zero hσ T0 hn]; simp
      · rw [show (⟨((0 : ℕ) : ℤ) + 1, 0⟩ : GaussianInt) = 1 from rfl]; simp
    | succ x ih =>
      refine ⟨fun hx => by push_cast at hx ⊢; exact ih.2 hx, fun hx => ?_⟩
      push_cast at hx ⊢
      have hx0 : (0 : ℤ) ≤ x := Int.natCast_nonneg x
      have b1 : 2 * (((x : ℤ) + 1) * (x + 1)) + 2 ≤ T := by nlinarith
      have two := h.two_rings_share hσ T0 hn rs ⟨(x : ℤ) + 1 + 1, 0⟩ ⟨x, 0⟩ ⟨(x : ℤ) + 1, 1⟩ ⟨(x : ℤ) + 1, 1⟩ (by simp only [Zsqrtd.norm_def]; ring) (by rw [nx, nx]; nlinarith)
      have q : (⟨(x : ℤ) + 1, 1⟩ : GaussianInt).norm = ((x : ℤ) + 1) * (x + 1) + 1 := by rw [Zsqrtd.norm_def]; ring
      rw [h.by_size hσ T0 hn s r ⟨x, 0⟩ ⟨x, 0⟩ rfl (by rw [nx]; nlinarith), h.by_size hσ T0 hn s r ⟨(x : ℤ) + 1, 1⟩ ⟨(x : ℤ) + 1, 1⟩ rfl (by rw [q]; nlinarith),
        split ((x : ℤ) + 1) 1 (by nlinarith), ih.1 (by nlinarith), ih.2 (by linarith), show (⟨1, 0⟩ : GaussianInt) = 1 from rfl] at two
      linear_combination two
  have abs : ∀ x : ℤ, 2 * (x * x) ≤ T → f W T r ⟨x, 0⟩ = ((x : ℝ) * x) * f W T r 1 := fun x hx => by
    have e : ((x.natAbs : ℤ)) * x.natAbs = x * x := Int.natAbs_mul_self
    have a := (sq x.natAbs).1 (by rw [e]; exact hx)
    rw [h.by_size hσ T0 hn r r ⟨x, 0⟩ ⟨x.natAbs, 0⟩ (by rw [nx, nx, e]) (by rw [nx]; nlinarith [mul_self_nonneg x]), a]
    congr 1; have t := congrArg (Int.cast (R := ℝ)) e; rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast] at t; exact t
  obtain ⟨x, y⟩ := g
  have ng : (⟨x, y⟩ : GaussianInt).norm = x * x + y * y := by rw [Zsqrtd.norm_def]; ring
  rw [ng] at le ⊢
  rw [split x y (by nlinarith [mul_self_nonneg x, mul_self_nonneg y]), abs x (by nlinarith [mul_self_nonneg y]), abs y (by nlinarith [mul_self_nonneg x])]
  push_cast; ring

/-- the unit: with a one on each of so many rings, each comes as often as the next -/
theorem the_unit (hT : 2 ≤ T) (hn : T + 2 ≤ n) (r : Fin n) : (T : ℝ) * f W T r 1 = 1 := by
  obtain ⟨s, rs⟩ := another (by omega) r
  obtain ⟨P, rP, sP, c⟩ := room_for (T - 2) (by omega) r s
  have one := h.fill_one (T := T) hσ (by omega) rs rP sP (a := 1) (b := 1) (by rw [norm1, c]; omega)
  have u : ∀ t : Fin n, f W T t 1 = f W T r 1 := fun t => h.by_size hσ (by omega) hn t r 1 1 rfl (by rw [norm1]; exact_mod_cast (by omega : 1 ≤ T))
  rw [u s, Finset.sum_congr rfl fun t _ => u t, Finset.sum_const, c, nsmul_eq_mul, Nat.cast_sub hT] at one
  push_cast at one; linear_combination one

/-- **each number is the size of what stands there, out of the whole** -/
theorem on_numbers (hT : 2 ≤ T) (hn : T + 2 ≤ n) (v : Fin n → GaussianInt) (s : size v = T) (r : Fin n) : W n (heap v) r = (v r).norm / T := by
  have u := fun t => h.the_unit hσ hT hn t
  have K0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have small : ∀ t, 2 * (v t).norm ≤ T → W n (heap v) t = (v t).norm / T := fun t le => by
    rw [h.f_is hσ v s, h.small_ones hσ (by omega) hn t _ le, eq_div_iff K0.ne', mul_assoc, mul_comm (f W _ t 1), u, mul_one]
  by_cases big : 2 * (v r).norm ≤ T
  · exact small r big
  · have nn : ∀ t, 0 ≤ (v t).norm := fun t => GaussianInt.norm_nonneg _
    have rest : ∀ t, t ≠ r → 2 * (v t).norm ≤ T := fun t ht => by
      have : (v r).norm + (v t).norm ≤ size v := by
        rw [size, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        exact add_le_add le_rfl (Finset.single_le_sum (f := fun t => (v t).norm) (fun t _ => nn t) (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩))
      push Not at big; linarith
    have one := (h.sum_one v (by rw [s]; exact_mod_cast (by omega : T ≠ 0))).2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), Finset.sum_congr rfl fun t ht => small t (rest t (Finset.ne_of_mem_erase ht)), ← Finset.sum_div] at one
    have all : ((v r).norm : ℝ) + ∑ t ∈ Finset.univ.erase r, ((v t).norm : ℝ) = T := by
      rw [Finset.add_sum_erase Finset.univ (fun t => ((v t).norm : ℝ)) (Finset.mem_univ r)]; exact_mod_cast s
    rw [eq_div_iff K0.ne']
    have := eq_sub_of_add_eq' all
    rw [this] at one; field_simp at one; linarith

end HowOften

/-! ## 3. What it has to be -/

theorem self_ring (r : Fin n) (H : List (Bits n)) : (self (atRing r H) : ℝ) = normSq (zs H r) / 2 := by rw [self_sum, Fin.sum_univ_one, atRing_num]

/-- **What a how often has to be.** Whatever keeps the three rules, each ring is the answer as often as its share: what is scored there, out of what is scored on the whole -/
theorem what_it_has_to_be (hσ : ∀ n, Joined (σ n)) (W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ) (h : HowOften σ W) (H : List (Bits n)) (live : self H ≠ 0) (r : Fin n) : W n H r = self (atRing r H) / self H := by
  choose g hg using whole H
  let v : Fin n → GaussianInt := fun r => 2 * g r
  have hv : ∀ r, (v r : ℂ) = (2 : ℕ) * zs H r := fun r => by simp only [v, map_mul, map_ofNat, hg]; push_cast; rfl
  have e : W n (heap v) = W n H := h.as_numbers H v 2 (by norm_num) hv
  -- as many empty rings beside as are wanted
  let ex : ∀ k : ℕ, Fin (n + k) → GaussianInt := fun k => Nat.rec v (fun j u => (Fin.last (n + j)).insertNth (α := fun _ => GaussianInt) 0 u) k
  let at' : ∀ k : ℕ, Fin (n + k) := fun k => Nat.rec r (fun j t => (Fin.last (n + j)).succAbove t) k
  have ex_v : ∀ k, ex k (at' k) = v r := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => show (Fin.last (n + k)).insertNth (α := fun _ => GaussianInt) 0 (ex k) ((Fin.last (n + k)).succAbove (at' k)) = _; rw [Fin.insertNth_apply_succAbove]; exact ih
  have ex_s : ∀ k, size (ex k) = size v := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      show ∑ t, ((Fin.last (n + k)).insertNth (α := fun _ => GaussianInt) 0 (ex k) t).norm = _
      rw [Fin.sum_univ_succAbove _ (Fin.last (n + k))]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, norm0, zero_add]; exact ih
  have ex_w : ∀ k, W (n + k) (heap (ex k)) (at' k) = W n (heap v) r := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => exact (h.with_room (Fin.last (n + k)) (ex k) (at' k)).trans ih
  have sz : size v = 4 * size g := by
    rw [size, size, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by simp only [v]; rw [Zsqrtd.norm_mul]; rfl
  have sg : (self H : ℝ) = size g / 2 := by
    rw [self_sum, size]; push_cast; congr 1; exact Finset.sum_congr rfl fun t _ => by rw [hg, normSq_g]
  have pos : 0 < size g := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun t _ => GaussianInt.norm_nonneg _) fun z => live ?_
    rw [← z, Int.cast_zero, zero_div] at sg; exact_mod_cast sg
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ size v by rw [sz]; linarith)
  have fin := h.on_numbers hσ (by omega) (by omega) (ex (T + 2)) ((ex_s (T + 2)).trans hT) (at' (T + 2))
  have tg : (T : ℝ) = 4 * size g := by exact_mod_cast hT.symm.trans sz
  rw [show ex (T + 2) (at' (T + 2)) = v r from ex_v (T + 2)] at fin
  have ng : ((v r).norm : ℝ) = 4 * (g r).norm := by simp only [v]; rw [Zsqrtd.norm_mul]; push_cast; congr 1
  rw [← e, ← ex_w (T + 2), fin, ng, tg, self_ring, sg, hg, normSq_g]
  have : (size g : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  field_simp

/-- and the shares are such a how often. So there is one, and no other -/
theorem the_shares_are_a_how_often : HowOften σ fun n H r => (self (atRing r H) : ℝ) / self H where
  one n H live := by
    have l : (self H : ℝ) ≠ 0 := by exact_mod_cast live
    have p : 0 ≤ (self H : ℝ) := by rw [self_sum]; exact div_nonneg (Finset.sum_nonneg fun _ _ => normSq_nonneg _) (by norm_num)
    refine ⟨fun r => div_nonneg (by rw [self_ring]; exact div_nonneg (normSq_nonneg _) (by norm_num)) p, ?_⟩
    rw [← Finset.sum_div, div_eq_one_iff_eq l, self_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun r _ => self_ring r H
  elsewhere n S c H r hc k l := by
    have a := k H H
    rw [cross_self, cross_self] at a
    have e := num_of_reads c _ _ (l H) 0
    rw [atRing_num, atRing_num] at e
    have c0 : (c : ℝ) * c ≠ 0 := by positivity
    show (self (atRing r (done (σ n) S H)) : ℝ) / self (done (σ n) S H) = self (atRing r H) / self H
    rw [self_ring, e, normSq_mul, normSq_natCast, a, self_ring]; push_cast; rw [mul_div_assoc, mul_div_mul_left _ _ c0]
  room n i G H a b r := by
    have e : ∀ r, zs G (i.succAbove r) = zs H r := fun r => by have := num_of_reads 1 _ _ (a r) 0; rw [atRing_num, atRing_num] at this; simpa using this
    have e0 : zs G i = 0 := by have := num_of_reads 1 _ _ b 0; rw [atRing_num] at this; simpa [zs] using this
    show (self (atRing (i.succAbove r) G) : ℝ) / self G = self (atRing r H) / self H
    rw [self_ring, self_ring, self_sum, self_sum, Fin.sum_univ_succAbove _ i, e0, normSq_zero, zero_add]; simp only [e]

/-! ## 4. Each of the three is needed -/

/-- two rings, with four and two scored on them -/
def lopsided : List (Bits 2) := [fun _ => (true, true), fun r => if r = 0 then (true, true) else (false, true)]
theorem lopsided_is : self lopsided = 6 ∧ self (atRing 0 lopsided) = 4 ∧ self (atRing 1 lopsided) = 2 := by decide

/-- **that anything comes at all does not follow.** Nought for every ring meets the other two rules -/
theorem nothing_need_come : ∃ W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ, Elsewhere σ W ∧ Room W ∧ W 2 lopsided 0 ≠ self (atRing 0 lopsided) / self lopsided := by
  refine ⟨fun _ _ _ => 0, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, ?_⟩
  rw [lopsided_is.1, lopsided_is.2.1]; norm_num

/-- without room, every ring may come as often as the next -/
theorem without_room : ∃ W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ, One W ∧ Elsewhere σ W ∧ W 2 lopsided 0 ≠ self (atRing 0 lopsided) / self lopsided := by
  refine ⟨fun n _ _ => (n : ℝ)⁻¹, fun n H live => ⟨fun _ => by positivity, ?_⟩, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  · have : (n : ℝ) ≠ 0 := fun e => live (by
      have n0 : n = 0 := by exact_mod_cast e
      subst n0
      have : (self H : ℝ) = 0 := by rw [self_sum]; simp
      exact_mod_cast this)
    simp [this]
  · rw [lopsided_is.1, lopsided_is.2.1]; norm_num

/-- without the second rule, the squares of the shares would do, made to add to one -/
theorem without_elsewhere : ∃ W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ, One W ∧ Room W ∧ W 2 lopsided 0 ≠ self (atRing 0 lopsided) / self lopsided := by
  refine ⟨fun n H r => (self (atRing r H) : ℝ) ^ 2 / ∑ s, (self (atRing s H) : ℝ) ^ 2, fun n H live => ⟨fun r => div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), ?_⟩, fun n i G H a b r => ?_, ?_⟩
  · rw [← Finset.sum_div, div_self]
    intro z
    have each := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg (self (atRing s H) : ℝ)).mp z
    refine live ?_
    have : (self H : ℝ) = 0 := by
      rw [self_sum, Finset.sum_div]; exact Finset.sum_eq_zero fun s hs => by rw [← self_ring]; exact pow_eq_zero_iff (two_ne_zero) |>.mp (each s hs)
    exact_mod_cast this
  · have e : ∀ r, (self (atRing (i.succAbove r) G) : ℝ) = self (atRing r H) := fun r => by
      have := num_of_reads 1 _ _ (a r) 0; rw [atRing_num, atRing_num] at this
      rw [self_ring, self_ring, this]; simp
    have e0 : (self (atRing i G) : ℝ) = 0 := by have := num_of_reads 1 _ _ b 0; rw [atRing_num] at this; rw [self_ring, this]; simp [zs]
    show (self (atRing (i.succAbove r) G) : ℝ) ^ 2 / ∑ s, (self (atRing s G) : ℝ) ^ 2 = _
    rw [Fin.sum_univ_succAbove _ i, e0]; simp only [e]; simp
  · simp only [Fin.sum_univ_two, lopsided_is.1, lopsided_is.2.1, lopsided_is.2.2]; norm_num

/-! ## 5. Any question, and not only "which ring?" -/

/-- **Any question at all comes as often as quantum theory says.** Take a question with `b` answers, each of them some runs merged, that asks everything, `N` times over. Lay its answers out side by side: on ring `e (x, a)` stands what answer `x` leaves on ring `a`. Then answer `x` comes as often as `tr (ρ A)` -/
theorem any_question (hσ : ∀ n, Joined (σ n)) (W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ) (h : HowOften σ W) {b k n : ℕ} (H : List (Bits k)) (live : self H ≠ 0) (N : ℕ) (hN : 1 ≤ N)
    (E : Fin b → List (List (Step k (m k)))) (all : ∑ x, (Ms (σ k) (E x))ᴴ * Ms (σ k) (E x) = (N : ℂ) • 1) (e : Fin b × Fin k ≃ Fin n) (c : ℕ) (hc : 1 ≤ c) (G : List (Bits n))
    (hG : ∀ x a, zs G (e (x, a)) = c * zs (done (σ k) (E x) H) a) (x : Fin b) : ((∑ a, W n G (e (x, a)) : ℝ) : ℂ) = (ρ [H] * A (σ k) N [E x]).trace := by
  have c0 : (c : ℝ) ^ 2 ≠ 0 := by positivity
  have l : (self H : ℝ) ≠ 0 := by exact_mod_cast live
  have N0 : (N : ℝ) ≠ 0 := by positivity
  have row : ∀ x, ∑ a, (self (atRing (e (x, a)) G) : ℝ) = c ^ 2 * self (done (σ k) (E x) H) := fun x => by
    rw [self_sum, Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [self_ring, hG, normSq_mul, normSq_natCast]; ring
  have full : ∑ x, (self (done (σ k) (E x) H) : ℝ) = N * self H := by
    have t : ∀ x, (self (done (σ k) (E x) H) : ℝ) = (star (zs H) ⬝ᵥ ((Ms (σ k) (E x))ᴴ * Ms (σ k) (E x)) *ᵥ zs H).re / 2 := fun x => by
      rw [Simple.self_is, Simple.done_is, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    simp only [t]; rw [← Finset.sum_div, ← re_sum, ← dotProduct_sum, ← sum_mulVec, all, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, Simple.self_is]; ring
  have tot : (self G : ℝ) = c ^ 2 * (N * self H) := by
    rw [self_sum, Finset.sum_div, ← Equiv.sum_comp e, Fintype.sum_prod_type, ← full, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [← row]; exact Finset.sum_congr rfl fun a _ => (self_ring _ _).symm
  have lG : self G ≠ 0 := fun z => by rw [z, Int.cast_zero] at tot; exact mul_ne_zero c0 (mul_ne_zero N0 l) tot.symm
  have val : ∑ a, W n G (e (x, a)) = share (σ k) N [E x] [H] := by
    simp only [what_it_has_to_be σ hσ W h G lG]; rw [← Finset.sum_div, row, tot, mul_div_mul_left _ _ c0, share]; simp
  rw [val]; exact Simple.share_is (σ k) N [E x] [H]

/-! ## 6. Many trials: how often, counted -/

section
variable {N : ℕ} (q : Fin n → ℝ) (r : Fin n)

/-- how far the count of `r` is from what is due, squared and weighed over all strings -/
theorem the_spread (one : ∑ a, q a = 1) (N : ℕ) : ∀ x : ℝ, ∑ s : Fin N → Fin n, (∏ i, q (s i)) * (x + ∑ i, ((if s i = r then 1 else 0) - q r)) ^ 2 = x ^ 2 + N * (q r * (1 - q r)) := by
  induction N with
  | zero => intro x; simp
  | succ N ih =>
    intro x
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
    have step : ∀ a : Fin n, ∑ s : Fin N → Fin n, (∏ i, q ((Fin.consEquiv fun _ => Fin n) (a, s) i)) * (x + ∑ i, ((if (Fin.consEquiv fun _ => Fin n) (a, s) i = r then 1 else 0) - q r)) ^ 2
        = q a * ((x + ((if a = r then 1 else 0) - q r)) ^ 2 + N * (q r * (1 - q r))) := fun a => by
      rw [← ih, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]; simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]; ring
    simp only [step]
    have e : ∀ a, q a * ((x + ((if a = r then 1 else 0) - q r)) ^ 2 + N * (q r * (1 - q r))) = q a * ((x - q r) ^ 2 + N * (q r * (1 - q r))) + (if a = r then q a * (2 * (x - q r) + 1) else 0) := fun a => by
      split_ifs <;> ring
    simp only [e]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, one, Finset.sum_ite_eq' Finset.univ r, if_pos (Finset.mem_univ r)]; push_cast; ring
end

/-- **How often, counted.** Do a trial `N` times afresh, and take the whole for one trial: a ring for each string of answers, holding what the string has of each. Give that one trial any how often that keeps the three rules.
Then a string comes as often as the product of its shares, so no answer leans on another. And all the strings in which `r` comes at a rate that is off its share by `δ` or more come, together, no oftener than `p (1 - p) / (N δ²)` -/
theorem counted (hσ : ∀ n, Joined (σ n)) (W : ∀ n : ℕ, List (Bits n) → Fin n → ℝ) (h : HowOften σ W) (H : List (Bits n)) (live : self H ≠ 0) (N : ℕ) (hN : 1 ≤ N) {n' : ℕ} (e : (Fin N → Fin n) ≃ Fin n') (c : ℕ) (hc : 1 ≤ c)
    (G : List (Bits n')) (hG : ∀ s, zs G (e s) = c * ∏ i, zs H (s i)) :
    (∀ s, W n' G (e s) = ∏ i, W n H (s i)) ∧
      ∀ (r : Fin n) (δ : ℝ), 0 < δ → ∑ s with δ ≤ |((Finset.univ.filter fun i => s i = r).card : ℝ) / N - W n H r|, W n' G (e s) ≤ W n H r * (1 - W n H r) / (N * δ ^ 2) := by
  have c0 : (c : ℝ) ^ 2 ≠ 0 := by positivity
  let q : Fin n → ℝ := fun a => W n H a
  have qs : ∀ a, q a = self (atRing a H) / self H := fun a => what_it_has_to_be σ hσ W h H live a
  have one : ∑ a, q a = 1 := (h.one n H live).2
  have l : (self H : ℝ) ≠ 0 := by exact_mod_cast live
  have tot : (self G : ℝ) * 2 = c ^ 2 * (2 * self H) ^ N := by
    rw [self_sum, div_mul_cancel₀ _ two_ne_zero, ← Equiv.sum_comp e]
    have t : ∀ s : Fin N → Fin n, normSq (zs G (e s)) = c ^ 2 * ∏ i, normSq (zs H (s i)) := fun s => by rw [hG, normSq_mul, normSq_natCast, map_prod]; ring
    simp only [t]; rw [← Finset.mul_sum, ← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun _ a => normSq (zs H a)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, self_sum]; congr 2; ring
  have lG : self G ≠ 0 := fun z => by
    rw [z, Int.cast_zero, zero_mul] at tot
    exact mul_ne_zero c0 (pow_ne_zero _ (mul_ne_zero two_ne_zero l)) tot.symm
  have strings : ∀ s, W n' G (e s) = ∏ i, q (s i) := fun s => by
    have lG' : (self G : ℝ) ≠ 0 := by exact_mod_cast lG
    rw [what_it_has_to_be σ hσ W h G lG, div_eq_iff lG']
    simp only [qs]; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, self_ring, hG, normSq_mul, normSq_natCast, map_prod]
    simp only [self_ring]; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have g : (self G : ℝ) = c ^ 2 * (2 * self H) ^ N / 2 := by rw [← tot]; ring
    rw [g, mul_pow]; field_simp
  refine ⟨strings, fun r δ hδ => ?_⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have q0 : ∀ a, 0 ≤ q a := (h.one n H live).1
  have sp := the_spread q r one N 0
  rw [le_div_iff₀ (by positivity)]
  have low : ∑ s with δ ≤ |((Finset.univ.filter fun i => s i = r).card : ℝ) / N - q r|, W n' G (e s) * (N * δ) ^ 2 ≤ ∑ s : Fin N → Fin n, (∏ i, q (s i)) * (0 + ∑ i, ((if s i = r then 1 else 0) - q r)) ^ 2 := by
    refine (Finset.sum_le_sum fun s hs => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => mul_nonneg (Finset.prod_nonneg fun i _ => q0 _) (sq_nonneg _))
    rw [strings]; refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => q0 _)
    have cnt : (0 : ℝ) + ∑ i, ((if s i = r then 1 else 0) - q r) = N * (((Finset.univ.filter fun i => s i = r).card : ℝ) / N - q r) := by
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring
    rw [cnt, mul_pow, mul_pow, ← sq_abs (_ - q r)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (Finset.mem_filter.mp hs).2 2) (sq_nonneg _)
  rw [sp, ← Finset.sum_mul] at low
  have : (∑ s with δ ≤ |((Finset.univ.filter fun i => s i = r).card : ℝ) / N - q r|, W n' G (e s)) * (N * δ ^ 2) * N ≤ (q r * (1 - q r)) * N := by nlinarith [low]
  exact le_of_mul_le_mul_right this N0

/-! ## 7. What the page itself says of the second rule -/

/-- **On the page, what is done elsewhere and a record can change places.** A line that moves neither the ring of an output nor the reference, and the line that records that output, come to one page in either order -/
theorem either_order {n M : ℕ} (θ : Fin M → Equiv.Perm (Fin (n + 1))) (s : Step (n + 1) M) (o : Output n) (hs : ¬ (Moves θ s 0 ∨ Moves θ s o.1.succ)) (P : Page n) :
    cross θ (.hold s) (cross θ (.record o) P) = cross θ (.record o) (cross θ (.hold s) P) :=
  hold_then_record θ s o hs P

end Minimal
#print axioms Minimal.what_it_has_to_be
#print axioms Minimal.the_shares_are_a_how_often
#print axioms Minimal.HowOften.alike
#print axioms Minimal.HowOften.nothing_there
#print axioms Minimal.nothing_need_come
#print axioms Minimal.without_room
#print axioms Minimal.without_elsewhere
#print axioms Minimal.any_question
#print axioms Minimal.counted
#print axioms Minimal.either_order
