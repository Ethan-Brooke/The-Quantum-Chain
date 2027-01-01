/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import Paper50Statement

/-!
Claim 4(d): (C1) to (C3) are together one statement, that nothing is kept but the relation.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
namespace Paper50.Bridge.Relation

variable {J : Type} [Fintype J] [DecidableEq J]

/-- the values of the elements, 1 and -1 -/
def sign (o : J → Bool) : J → ℝ := fun j => if o j then 1 else -1

/-- a comparison that adds over pairs of elements -/
def compare (A : Matrix J J ℝ) (o o' : J → Bool) : ℝ := sign o ⬝ᵥ (A *ᵥ sign o')

/-- `Machine.Kept`, written with `compare`. -/
def Kept (C : Machine J) (A : Matrix J J ℝ) : Prop :=
  ∀ s x y, compare A (C.read (C.act s x)) (C.read (C.act s y)) = compare A (C.read x) (C.read y)

/-- `Machine.OnlyTheRelation`, written with `compare` -/
def OnlyTheRelation (C : Machine J) : Prop :=
  (∀ f : (J → Bool) → Prop, (∀ s x, f (C.read (C.act s x)) ↔ f (C.read x)) → ∀ o o', f o ↔ f o') ∧
  ∃ A : Matrix J J ℝ, Aᵀ = A ∧ Kept C A ∧ (∀ v, A *ᵥ v = 0 → v = 0) ∧
    ∀ B : Matrix J J ℝ, Bᵀ = B → Kept C B → ∃ c : ℝ, B = c • A

theorem compare_sum (A : Matrix J J ℝ) (o o' : J → Bool) :
    compare A o o' = ∑ j, ∑ k, A j k * (if o j then (1 : ℝ) else -1) * (if o' k then (1 : ℝ) else -1) := by
  simp only [compare, sign, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem c3 (C : Machine J) : C.UniqueComparison ↔ ∀ A : Matrix J J ℝ, Aᵀ = A → Kept C A → ∃ c : ℝ, A = c • 1 := by
  simp only [Machine.UniqueComparison, Machine.Kept, Kept, compare_sum]

theorem kept_is (C : Machine J) (A : Matrix J J ℝ) : C.Kept A ↔ Kept C A := by
  simp only [Machine.Kept, Kept, compare_sum]

theorem relation_is (C : Machine J) : C.OnlyTheRelation ↔ OnlyTheRelation C := by
  simp only [Machine.OnlyTheRelation, OnlyTheRelation, kept_is]

theorem agree (o o' : J → Bool) : sign o ⬝ᵥ sign o' = 2 * ((Finset.univ.filter fun j => o j = o' j).card : ℝ) - Fintype.card J := by
  have one : ∀ j, sign o j * sign o' j = 2 * (if o j = o' j then 1 else 0) - 1 := fun j => by
    simp only [sign]; cases o j <;> cases o' j <;> simp <;> norm_num
  simp only [dotProduct, one, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem c1 (C : Machine J) : C.Reversibility ↔ Kept C 1 := by
  simp only [Machine.Reversibility, Kept, compare, one_mulVec, agree]
  refine forall_congr' fun s => forall_congr' fun x => forall_congr' fun y => ⟨fun h => by rw [h], fun h => ?_⟩
  have : ((Finset.univ.filter fun j => C.read (C.act s x) j = C.read (C.act s y) j).card : ℝ) = (Finset.univ.filter fun j => C.read x j = C.read y j).card := by linarith
  exact_mod_cast this

theorem sign_inj {o o' : J → Bool} (h : sign o = sign o') : o = o' := by
  funext j; have := congrFun h j; simp only [sign] at this
  cases h1 : o j <;> cases h2 : o' j <;> simp [h1, h2] at this ⊢ <;> norm_num at this

/-- With (C1) the read-out after a move depends only on the read-out before it, and is different
for different ones. -/
theorem same_iff {C : Machine J} (h1 : C.Reversibility) (s : C.Move) (x y : C.Internal) : C.read (C.act s x) = C.read (C.act s y) ↔ C.read x = C.read y := by
  have full : ∀ o o' : J → Bool, o = o' ↔ (Finset.univ.filter fun j => o j = o' j).card = Fintype.card J := fun o o' => by
    rw [← Finset.card_univ, Finset.card_filter_eq_iff]; simp [funext_iff]
  rw [full, full, h1]

/-- (C1) to (C3) give the sentence. -/
theorem sentence {C : Machine J} (h1 : C.Reversibility) (h2 : C.Reachability) (h3 : C.UniqueComparison) : OnlyTheRelation C := by
  constructor
  · intro f hf o o'
    have go : ∀ (w : List C.Move) x, f (C.read (C.run w x)) ↔ f (C.read x) := fun w => by
      induction w with
      | nil => exact fun x => Iff.rfl
      | cons s w ih => exact fun x => (ih (C.act s x)).trans (hf s x)
    obtain ⟨⟨x⟩, h⟩ := h2
    obtain ⟨w, rfl⟩ := h x o; obtain ⟨w', rfl⟩ := h x o'
    exact (go w x).trans (go w' x).symm
  · exact ⟨1, transpose_one, (c1 C).1 h1, fun v hv => by simpa using hv, (c3 C).1 h3⟩

/-! ## The other way -/

/-- all elements 1, and all but one -/
def top : J → Bool := fun _ => true
def but (j : J) : J → Bool := fun i => decide (i ≠ j)

theorem unit (j : J) : sign (top : J → Bool) - sign (but j) = fun i => if i = j then (2 : ℝ) else 0 := by
  funext i; by_cases h : i = j <;> simp [sign, top, but, h]; norm_num

/-- Every vector is a sum of settings. -/
theorem sums (v : J → ℝ) : v = ∑ j, (v j / 2) • (sign (top : J → Bool) - sign (but j)) := by
  funext i; simp [unit]

theorem second_moment (i j : J) : (∑ o : J → Bool, sign o i * sign o j) = if i = j then (Fintype.card (J → Bool) : ℝ) else 0 := by
  by_cases h : i = j
  · subst h
    have : ∀ o : J → Bool, sign o i * sign o i = 1 := fun o => by simp only [sign]; split_ifs <;> norm_num
    simp [this]
  · rw [if_neg h]
    let F : (J → Bool) ≃ (J → Bool) := ⟨fun o => Function.update o i (!o i), fun o => Function.update o i (!o i), fun o => by simp, fun o => by simp⟩
    have flip : ∀ o, sign (F o) i * sign (F o) j = - (sign o i * sign o j) := fun o => by
      have : F o = Function.update o i (!o i) := rfl
      simp only [sign, this, Function.update_self, Function.update_of_ne (Ne.symm h)]
      cases o i <;> cases o j <;> simp
    have e := Equiv.sum_comp F fun o => sign o i * sign o j
    simp only [flip, Finset.sum_neg_distrib] at e
    linarith

theorem every_setting [Nonempty J] {C : Machine J} (h : ∀ f : (J → Bool) → Prop, (∀ s x, f (C.read (C.act s x)) ↔ f (C.read x)) → ∀ o o', f o ↔ f o') :
    ∀ o, ∃ x, C.read x = o := by
  have k := h (fun o => ∃ x, C.read x = o) fun s x => ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨C.act s x, rfl⟩⟩
  by_cases ne : Nonempty C.Internal
  · obtain ⟨x⟩ := ne
    exact fun o => (k (C.read x) o).1 ⟨x, rfl⟩
  · exfalso
    obtain ⟨j⟩ := ‹Nonempty J›
    have := h (fun o => o j = true) (fun s x => (ne ⟨x⟩).elim) (fun _ => true) (fun _ => false)
    simp at this

/-- **If a comparison is kept that leaves nothing out, then the agreement is kept.** -/
theorem agreement_kept {C : Machine J} (every : ∀ o, ∃ x, C.read x = o) {A : Matrix J J ℝ} (kept : Kept C A) (nd : ∀ v, A *ᵥ v = 0 → v = 0) : Kept C 1 := by
  intro s
  choose st hst using every
  -- the move as a matrix
  let col : J → J → ℝ := fun j => (1 / 2 : ℝ) • (sign (C.read (C.act s (st top))) - sign (C.read (C.act s (st (but j)))))
  let M : Matrix J J ℝ := fun i j => col j i
  have Mv : ∀ v, M *ᵥ v = ∑ j, v j • col j := fun v => by
    funext i; simp [M, mulVec, dotProduct, mul_comm]
  have k : ∀ x y, sign (C.read (C.act s x)) ⬝ᵥ (A *ᵥ sign (C.read (C.act s y))) = sign (C.read x) ⬝ᵥ (A *ᵥ sign (C.read y)) := fun x y => kept s x y
  -- against any state after the move, a sum of settings goes over to the sum
  have left : ∀ v y, (M *ᵥ v) ⬝ᵥ (A *ᵥ sign (C.read (C.act s y))) = v ⬝ᵥ (A *ᵥ sign (C.read y)) := fun v y => by
    conv_rhs => rw [sums v]
    rw [Mv]
    simp only [sum_dotProduct, smul_dotProduct, col, sub_dotProduct, k, hst, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have both : ∀ v u, (M *ᵥ v) ⬝ᵥ (A *ᵥ (M *ᵥ u)) = v ⬝ᵥ (A *ᵥ u) := fun v u => by
    conv_rhs => rw [sums u]
    rw [Mv u]
    simp only [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, col, mulVec_sub, dotProduct_sub, left, hst, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have inj : ∀ u, M *ᵥ u = 0 → u = 0 := fun u hu => nd u (by
    have : ∀ v, v ⬝ᵥ (A *ᵥ u) = 0 := fun v => by rw [← both, hu]; simp
    exact dotProduct_eq_zero _ fun v => by rw [dotProduct_comm]; exact this v)
  have injM : Function.Injective M.mulVec := fun a b h => by
    have := inj (a - b) (by rw [mulVec_sub]; exact sub_eq_zero.2 h); exact sub_eq_zero.1 this
  have onto : Function.Surjective M.mulVec := (mulVecLin M).surjective_of_injective injM
  -- the comparison leaves nothing out on the left either
  have ndl : ∀ v, (∀ u, v ⬝ᵥ (A *ᵥ u) = 0) → v = 0 := fun v hv => by
    have : Function.Surjective A.mulVec := (mulVecLin A).surjective_of_injective fun a b h => by
      have := nd (a - b) (by rw [mulVec_sub]; exact sub_eq_zero.2 h); exact sub_eq_zero.1 this
    exact dotProduct_eq_zero _ fun w => by obtain ⟨u, rfl⟩ := this w; exact hv u
  have lin : ∀ x, sign (C.read (C.act s x)) = M *ᵥ sign (C.read x) := fun x => by
    refine sub_eq_zero.1 (ndl _ fun w => ?_)
    obtain ⟨u, rfl⟩ := onto w
    rw [sub_dotProduct, both]
    have : sign (C.read (C.act s x)) ⬝ᵥ (A *ᵥ (M *ᵥ u)) = sign (C.read x) ⬝ᵥ (A *ᵥ u) := by
      conv_rhs => rw [sums u]
      rw [Mv u]
      simp only [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, col, mulVec_sub, dotProduct_sub, k, hst, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact sub_eq_zero.2 this
  -- it only rearranges the settings
  let φ : (J → Bool) → (J → Bool) := fun o => C.read (C.act s (st o))
  have φM : ∀ o, sign (φ o) = M *ᵥ sign o := fun o => by simpa [hst] using lin (st o)
  have φi : Function.Injective φ := fun o o' h => sign_inj (injM (by
    show M *ᵥ sign o = M *ᵥ sign o'
    rw [← φM, ← φM, h]))
  let Φ : (J → Bool) ≃ (J → Bool) := Equiv.ofBijective φ (Finite.injective_iff_bijective.1 φi)
  have card0 : (Fintype.card (J → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have MMt : M * Mᵀ = 1 := by
    ext a b
    have e := Equiv.sum_comp Φ fun o => sign o a * sign o b
    rw [second_moment] at e
    have : ∑ o : J → Bool, sign (Φ o) a * sign (Φ o) b = Fintype.card (J → Bool) * (M * Mᵀ) a b := by
      have : ∀ o, sign (Φ o) a * sign (Φ o) b = ∑ i, ∑ j, M a i * M b j * (sign o i * sign o j) := fun o => by
        have : sign (Φ o) = M *ᵥ sign o := φM o
        rw [this]; simp only [mulVec, dotProduct, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [this]
      rw [Finset.sum_comm]
      simp only [fun i => Finset.sum_comm (s := (Finset.univ : Finset (J → Bool))) (t := (Finset.univ : Finset J)) (f := fun o j => M a i * M b j * (sign o i * sign o j)), ← Finset.mul_sum, second_moment]
      simp [mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this] at e
    rw [one_apply]
    split_ifs at e ⊢ with h
    · exact mul_left_cancel₀ card0 (by rw [e, mul_one])
    · exact (mul_eq_zero.1 e).resolve_left card0
  have MtM : Mᵀ * M = 1 := mul_eq_one_comm.1 MMt
  intro x y
  simp only [compare, one_mulVec, lin]
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, MtM, one_mulVec]

theorem reached {C : Machine J} (h1 : C.Reversibility) (every : ∀ o, ∃ x, C.read x = o) (x : C.Internal)
    (h : ∀ f : (J → Bool) → Prop, (∀ s x, f (C.read (C.act s x)) ↔ f (C.read x)) → ∀ o o', f o ↔ f o') (o : J → Bool) : ∃ w, C.read (C.run w x) = o := by
  classical
  let R : (J → Bool) → Prop := fun o => ∃ w, C.read (C.run w x) = o
  have snoc : ∀ (w : List C.Move) s, C.run (w ++ [s]) x = C.act s (C.run w x) := fun w s => by simp [Machine.run]
  have fwd : ∀ s y, R (C.read y) → R (C.read (C.act s y)) := fun s y ⟨w, hw⟩ => ⟨w ++ [s], by rw [snoc]; exact (same_iff h1 s _ _).2 hw⟩
  refine (h R (fun s y => ⟨fun hy => ?_, fwd s y⟩) (C.read x) o).1 ⟨[], rfl⟩
  -- a move takes the reached settings into themselves, one to one, and so onto
  choose st hst using every
  let g : {o // R o} → {o // R o} := fun o => ⟨C.read (C.act s (st o.1)), fwd s _ (by rw [hst]; exact o.2)⟩
  have gi : Function.Injective g := fun a b e => by
    have := (same_iff h1 s _ _).1 (congrArg Subtype.val e); rw [hst, hst] at this; exact Subtype.ext this
  obtain ⟨⟨o', ho'⟩, e⟩ := (Finite.injective_iff_surjective.1 gi) ⟨_, hy⟩
  have := (same_iff h1 s _ _).1 (congrArg Subtype.val e); rw [hst] at this; rw [← this]; exact ho'

/-- Three of the four conditions are together one statement. -/
theorem nothing_but_the_relation [Nonempty J] (C : Machine J) :
    (C.Reversibility ∧ C.Reachability ∧ C.UniqueComparison) ↔ OnlyTheRelation C := by
  refine ⟨fun ⟨h1, h2, h3⟩ => sentence h1 h2 h3, fun ⟨h, A, sym, kept, nd, one⟩ => ?_⟩
  have every := every_setting h
  have k1 := agreement_kept every kept nd
  have h1 := (c1 C).2 k1
  refine ⟨h1, ⟨⟨(every fun _ => true).choose⟩, fun x o => reached h1 every x h o⟩, (c3 C).2 fun B hB kB => ?_⟩
  obtain ⟨c, hc⟩ := one B hB kB
  obtain ⟨a, ha⟩ := one 1 transpose_one k1
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨j⟩ := ‹Nonempty J›
    have := congrFun (congrFun ha j) j; simp at this
  exact ⟨c / a, by rw [ha, smul_smul, div_mul_cancel₀ _ a0, hc]⟩

theorem one_statement [Nonempty J] (C : Machine J) :
    C.Reversibility ∧ C.Reachability ∧ C.UniqueComparison ↔ C.OnlyTheRelation := by
  rw [relation_is]; exact nothing_but_the_relation C

end Paper50.Bridge.Relation
