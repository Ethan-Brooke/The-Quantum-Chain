/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PaperMore
import OneBook

/-!
**Runs that are there together, had in one run of the machine.**
A thing is many copies of its strips, side by side on one page, and nothing says which copy a mark came from. Then:
1. One run of the page does a different run in each copy. It makes no record, and it can be taken back.
2. So merged runs on a family are one run of the page, from copies that stand alike. Nothing new is put in.
3. Whatever would pick which run is done, and leaves no trace of the pick, picks nothing: there is one way only that it can stand.
4. If the marks say which group of strips they came from, and still not which copy, what is told is the amplitude on each group, and no more.
5. Merged runs leave the shares of what was found before as they were just when their columns are at right angles and of one size.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages
open Simple (turn val)
variable [Movers] {n : ℕ}

/-! ## 1 and 2. One run of the page -/

/-- **Merged runs on a family are one run of one page.** The page has a copy of the strips for each way of the family with each of the runs. It starts with the copies standing as the family does, over and over. The one run `W` does run `i` in the copies that belong to it. What the copies then read is the family after the merged runs, no more and no less. And `W` can be taken back -/
theorem in_one_run (S : Merged n) (F : Fam n) : ∃ (ring : (Fin S.length × Fin F.length) × Fin n ≃ Fin ((S.length * F.length) * n)) (W : Run ((S.length * F.length) * n)) (X : Reading ((S.length * F.length) * n)),
    (∀ c, copy ring c X = F[c.2]) ∧ (∀ Z c, copy ring c (run W Z) = run S[c.1] (copy ring c Z)) ∧
    ((List.finRange S.length).flatMap fun i => (List.finRange F.length).map fun k => copy ring (i, k) (run W X)) = after S F ∧
    Function.Injective (run W) := by
  have fam : ∀ {α : Type} (L : List α), ((List.finRange L.length).map fun k => L[k]) = L := fun L => by
    apply List.ext_getElem <;> simp
  let ring : (Fin S.length × Fin F.length) × Fin n ≃ Fin ((S.length * F.length) * n) := (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv
  obtain ⟨W, hW⟩ := in_every_copy ring fun c => S[c.1]
  let X : Reading ((S.length * F.length) * n) := fun q => F[(ring.symm q).1.2] (ring.symm q).2
  have hX : ∀ c, copy ring c X = F[c.2] := fun c => by funext r; exact congrArg (fun q : (Fin S.length × Fin F.length) × Fin n => (F[q.1.2] : Reading n) q.2) (ring.symm_apply_apply (c, r))
  refine ⟨ring, W, X, hX, hW, ?_, fun x y h => ?_⟩
  · simp only [hW, hX, after]
    have a : ∀ i : Fin S.length, ((List.finRange F.length).map fun k => run S[i] F[k]) = F.map (run S[i]) := fun i => by
      conv_rhs => rw [← fam F, List.map_map]
      rfl
    simp only [a]
    conv_rhs => rw [← fam S, List.flatMap_map]
  · have v : ∀ z, vec z = (mat1 W)ᴴ *ᵥ vec (run W z) := fun z => by rw [vec_run, mulVec_mulVec, mat1_unitary, one_mulVec]
    have e : vec x = vec y := by rw [v x, v y, h]
    have one : ∀ p q : Bool × Bool, val p = val q → p = q := by
      rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [val, Complex.ext_iff] <;> norm_num
    exact funext fun r => one _ _ (congrFun e r)

/-! ## 3. No pick without a trace -/

/-- **No pick without a trace.** Something stands at `l`, and by that the page does `A l`. The two together lose nothing, and afterwards the something stands always the same. Then there is just one way that it can stand, and one run that is done -/
theorem no_pick_without_a_trace {Λ X : Type} [Nonempty X] (A : Λ → Equiv.Perm X) (f : Λ × X → Λ × X) (lost : Function.Injective f) (l₀ : Λ) (h : ∀ l x, f (l, x) = (l₀, A l x)) : Subsingleton Λ := by
  obtain ⟨y⟩ := ‹Nonempty X›
  refine ⟨fun l m => ?_⟩
  have : f (l, (A l).symm y) = f (m, (A m).symm y) := by rw [h, h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Prod.fst (lost this)

/-! ## 4. Told by groups -/

/-- how many outputs `e` and `x` have alike on the strips of `g` -/
def alikeOn (g : Finset (Fin n)) (e x : Reading n) : ℕ := ∑ a ∈ g, (((e a).1 == (x a).1).toNat + ((e a).2 == (x a).2).toNat)

theorem alike_place : ∀ p q : (Bool × Bool), (((p.1 == q.1).toNat + (p.2 == q.2).toNat : ℕ) : ℝ) = 1 + ((val p).re * (val q).re + (val p).im * (val q).im) / 2 := by
  rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [val] <;> norm_num

theorem on_group (g : Finset (Fin n)) (e : Reading n) (F : Fam n) : ((F.map fun x => (alikeOn g e x : ℝ)).sum) = g.card * F.length + (∑ a ∈ g, ((val (e a)).re * (num F a).re + (val (e a)).im * (num F a).im)) / 2 := by
  induction F with
  | nil => simp [num]
  | cons x F ih =>
    have c : ∀ a, num (x :: F) a = val (x a) + num F a := fun a => by simp [num, vec]
    rw [List.map_cons, List.sum_cons, ih, alikeOn, Nat.cast_sum]
    simp only [alike_place, c, Complex.add_re, Complex.add_im, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, List.length_cons, mul_add, ← Finset.sum_div]
    push_cast; ring

/-- **Marks that say which group, and not which copy, tell the amplitude on that group, and nothing else** -/
theorem told_by_groups (g : Finset (Fin n)) (F G : Fam n) :
    (∀ e e' : Reading n, (F.map fun x => (alikeOn g e x : ℝ)).sum - (F.map fun x => (alikeOn g e' x : ℝ)).sum = (G.map fun x => (alikeOn g e x : ℝ)).sum - (G.map fun x => (alikeOn g e' x : ℝ)).sum) ↔ ∀ a ∈ g, num F a = num G a := by
  constructor
  · intro h a ha
    have key : ∀ p q : (Bool × Bool), ((val p).re - (val q).re) * ((num F a).re - (num G a).re) + ((val p).im - (val q).im) * ((num F a).im - (num G a).im) = 0 := fun p q => by
      have := h (fun b => if b = a then p else (true, true)) (fun b => if b = a then q else (true, true))
      rw [on_group, on_group, on_group, on_group] at this
      have s : ∀ (r : (Bool × Bool)) (H : Fam n), ∑ b ∈ g, ((val (if b = a then r else (true, true))).re * (num H b).re + (val (if b = a then r else (true, true))).im * (num H b).im) =
          ((val r).re * (num H a).re + (val r).im * (num H a).im) + ∑ b ∈ g.erase a, ((val (true, true)).re * (num H b).re + (val (true, true)).im * (num H b).im) := fun r H => by
        rw [← Finset.add_sum_erase _ _ ha, if_pos rfl]; congr 1
        exact Finset.sum_congr rfl fun b hb => by rw [if_neg (Finset.ne_of_mem_erase hb)]
      rw [s, s, s, s] at this; linarith
    have x := key (true, false) (false, false); have y := key (true, true) (true, false)
    simp [val] at x y
    exact Complex.ext (by linarith) (by linarith)
  · intro h e e'
    have s : ∀ e : Reading n, ∑ a ∈ g, ((val (e a)).re * (num F a).re + (val (e a)).im * (num F a).im) = ∑ a ∈ g, ((val (e a)).re * (num G a).re + (val (e a)).im * (num G a).im) := fun e => Finset.sum_congr rfl fun a ha => by rw [h a ha]
    rw [on_group, on_group, on_group, on_group, s, s]; ring

/-! ## 5. What was found before is left alone -/

/-- the size of an amplitude -/
noncomputable def size (z : Fin n → ℂ) : ℝ := ∑ a, normSq (z a)

theorem size_is (z : Fin n → ℂ) : ((size z : ℝ) : ℂ) = star z ⬝ᵥ z := by
  simp only [size, dotProduct, ofReal_sum, normSq_eq_conj_mul_self, Pi.star_apply, RCLike.star_def]

/-- **Merged runs leave the shares of what was found before as they were** (whatever two things were found) just when the columns of their table are at right angles and of one size -/
theorem leaves_what_was_found (S : Merged n) : (∀ P Q : Fam n, size (num (after S P)) * size (num Q) = size (num (after S Q)) * size (num P)) ↔ ∃ c : ℝ, (mat S)ᴴ * mat S = (c : ℂ) • 1 := by
  have sz : ∀ z, ((size (mat S *ᵥ z) : ℝ) : ℂ) = star z ⬝ᵥ (((mat S)ᴴ * mat S) *ᵥ z) := fun z => by
    rw [size_is, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, by ext i; exact i.elim0⟩
    set H := (mat S)ᴴ * mat S with hH
    have herm : ∀ i j, H j i = star (H i j) := fun i j => by
      have : Hᴴ = H := by rw [hH, conjTranspose_mul, conjTranspose_conjTranspose]
      conv_lhs => rw [← this]
      rfl
    let o : Fin n := ⟨0, hn⟩
    -- the size of what comes of any whole amplitude goes by its own size
    have all : ∀ w : Fin n → GaussianInt, (star (fun r => (2 * (w r : ℂ))) ⬝ᵥ (H *ᵥ fun r => 2 * (w r : ℂ))) * 4 = (star (fun r => 2 * (((Pi.single o 1 : Fin n → GaussianInt) r : GaussianInt) : ℂ)) ⬝ᵥ (H *ᵥ fun r => 2 * (((Pi.single o 1 : Fin n → GaussianInt) r : GaussianInt) : ℂ))) * (star (fun r => (2 * (w r : ℂ))) ⬝ᵥ fun r => (2 * (w r : ℂ))) := fun w => by
      obtain ⟨P, hP⟩ := every_number w; obtain ⟨Q, hQ⟩ := every_number (Pi.single o 1)
      have := congrArg (fun t : ℝ => (t : ℂ)) (h P Q)
      simp only [ofReal_mul, num_after, sz, size_is, hP, hQ] at this
      have four : (star (fun r => 2 * (((Pi.single o 1 : Fin n → GaussianInt) r : GaussianInt) : ℂ)) ⬝ᵥ fun r => 2 * (((Pi.single o 1 : Fin n → GaussianInt) r : GaussianInt) : ℂ)) = 4 := by
        rw [dotProduct, Finset.sum_eq_single o (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]; simp; norm_num
      rw [four] at this; exact this
    have quad : ∀ (w : Fin n → GaussianInt), star (fun r => (2 * (w r : ℂ))) ⬝ᵥ (H *ᵥ fun r => 2 * (w r : ℂ)) = 4 * ∑ i, ∑ j, star (w i : ℂ) * H i j * (w j : ℂ) := fun w => by
      simp only [dotProduct, mulVec, Pi.star_apply, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show star (2 : ℂ) = 2 by simp]; ring
    have norm : ∀ (w : Fin n → GaussianInt), (star (fun r => (2 * (w r : ℂ))) ⬝ᵥ fun r => 2 * (w r : ℂ)) = 4 * ∑ i, star (w i : ℂ) * (w i : ℂ) := fun w => by
      simp only [dotProduct, Pi.star_apply, star_mul', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show star (2 : ℂ) = 2 by simp]; ring
    have go : ∀ (w : Fin n → GaussianInt), ∑ i, ∑ j, star (w i : ℂ) * H i j * (w j : ℂ) = H o o * ∑ i, star (w i : ℂ) * (w i : ℂ) := fun w => by
      have a := all w
      rw [quad, quad, norm] at a
      have s : ∑ i, ∑ j, star (((Pi.single o 1 : Fin n → GaussianInt) i : GaussianInt) : ℂ) * H i j * (((Pi.single o 1 : Fin n → GaussianInt) j : GaussianInt) : ℂ) = H o o := by
        rw [Finset.sum_eq_single o (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp), Finset.sum_eq_single o (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]; simp
      rw [s] at a; linear_combination a / 16
    have diag : ∀ a, H a a = H o o := fun a => by
      have := go (Pi.single a 1)
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp), Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp), Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)] at this
      simpa using this
    have offd : ∀ a b, a ≠ b → H a b = 0 := fun a b ab => by
      have two : ∀ u : GaussianInt, star (u : ℂ) * (u : ℂ) = 1 → star (u : ℂ) * H b a + H a b * (u : ℂ) = 0 := fun u hu => by
        have := go (fun r => if r = a then 1 else if r = b then u else 0)
        have sp : ∀ f : Fin n → ℂ, (∀ r, r ≠ a → r ≠ b → f r = 0) → ∑ r, f r = f a + f b := fun f hf => by
          rw [← Finset.sum_pair ab]; exact (Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by simp at hr; exact hf r hr.1 hr.2).symm
        rw [sp _ (fun r ra rb => by simp [ra, rb]), sp _ (fun r ra rb => by simp [ra, rb]), sp _ (fun r ra rb => by simp [ra, rb]), sp _ (fun r ra rb => by simp [ra, rb])] at this
        simp only [if_pos, if_neg ab.symm, map_one, star_one, one_mul, mul_one] at this
        rw [diag a, diag b] at this
        linear_combination this
      have p := two 1 (by simp); have q := two ⟨0, 1⟩ (by simp [GaussianInt.toComplex_def])
      simp [GaussianInt.toComplex_def] at p q
      have q' : H a b = H b a := by
        have := congrArg (fun z => z * I) q
        simp only [add_mul, zero_mul, neg_mul] at this
        linear_combination (norm := (ring_nf; simp [Complex.I_sq]; try ring)) (-1 : ℂ) * this
      linear_combination (p + q') / 2
    refine ⟨(H o o).re, ?_⟩
    have re : ((H o o).re : ℂ) = H o o := by
      have := herm o o; exact Complex.conj_eq_iff_re.1 this.symm
    ext i j
    rcases eq_or_ne i j with rfl | ij
    · simp [diag i, re]
    · simp [offd i j ij, ij]
  · rintro ⟨c, hc⟩ P Q
    have : ∀ R : Fam n, size (num (after S R)) = c * size (num R) := fun R => by
      apply ofReal_injective
      rw [num_after, sz, hc, smul_mulVec, one_mulVec, dotProduct_smul, ← size_is]; simp
    rw [this, this]; ring

end Minimal.Stages
#print axioms Minimal.Stages.in_one_run
#print axioms Minimal.Stages.no_pick_without_a_trace
#print axioms Minimal.Stages.told_by_groups
#print axioms Minimal.Stages.leaves_what_was_found

namespace Minimal.Stages
variable [Movers] {n : ℕ}
/-- **One of three.** Each of `L` copies has the one run or the other, by an allotment that something picks, and no trace is left of the pick. Then there is one allotment only: all have the first, or all have the second, or both runs are there -/
theorem one_of_three {Λ : Type} {L : ℕ} (u : Fin 2 → Run n) (j : Λ → Fin L → Fin 2) (f : Λ × (Fin L → Reading n) → Λ × (Fin L → Reading n)) (lost : Function.Injective f) (l₀ : Λ) (h : ∀ l X, f (l, X) = (l₀, fun b => run (u (j l b)) (X b))) :
    Subsingleton Λ ∧ ∀ l, (∀ b, j l b = 0) ∨ (∀ b, j l b = 1) ∨ (∃ b, j l b = 0) ∧ ∃ b, j l b = 1 := by
  have inj : ∀ l, Function.Injective fun X : Fin L → Reading n => fun b => run (u (j l b)) (X b) := fun l X Y e => congrArg Prod.snd (lost ((h l X).trans ((congrArg (Prod.mk l₀) e).trans (h l Y).symm)))
  refine ⟨no_pick_without_a_trace (fun l => Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (inj l))) f lost l₀ fun l X => h l X, fun l => ?_⟩
  by_cases a : ∀ b, j l b = 0
  · exact .inl a
  by_cases c : ∀ b, j l b = 1
  · exact .inr (.inl c)
  push Not at a c
  obtain ⟨b, hb⟩ := a; obtain ⟨d, hd⟩ := c
  exact .inr (.inr ⟨⟨d, by omega⟩, ⟨b, by omega⟩⟩)
end Minimal.Stages
#print axioms Minimal.Stages.one_of_three
