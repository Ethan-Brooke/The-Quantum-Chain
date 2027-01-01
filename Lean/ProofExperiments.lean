/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import Paper50Statement

/-! Experiments, from the definitions of the formal statement: Born's rule has the symmetry, and an outcome that leaves nothing does not occur. -/

set_option autoImplicit false
open Matrix Complex Filter Topology
namespace Paper50.Bridge

variable {n m : ℕ}

/-- the squared amplitude that an outcome leaves -/
noncomputable def sq (v : Fin n → ℂ) : ℝ := ∑ r, ‖v r‖ ^ 2

theorem sq_nonneg (v : Fin n → ℂ) : 0 ≤ sq v := Finset.sum_nonneg fun _ _ => by positivity
theorem sq_zero {v : Fin n → ℂ} : sq v = 0 ↔ v = 0 := by
  unfold sq
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity]
  constructor
  · intro h; funext r; simpa using h r (Finset.mem_univ r)
  · rintro rfl; simp

theorem sq_mul (M : Matrix (Fin n) (Fin n) ℂ) (c : ℕ) (h : Mᴴ * M = (c : ℂ) ^ 2 • 1) (v : Fin n → ℂ) : sq (M *ᵥ v) = (c : ℝ) ^ 2 * sq v := by
  have f : ∀ w : Fin n → ℂ, ((sq w : ℝ) : ℂ) = star w ⬝ᵥ w := fun w => by
    unfold sq; rw [dotProduct]; push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  have : ((sq (M *ᵥ v) : ℝ) : ℂ) = (((c : ℝ) ^ 2 * sq v : ℝ) : ℂ) := by
    rw [f, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← f]; push_cast; ring
  exact_mod_cast this

/-- nothing is lost in a question: summed over its answers, the squares are what they were, `c²` times -/
theorem kept (a : Experiment n) (k : ℕ) (w : Fin k → Fin n) :
    ∑ g : Fin n, sq (a.left (k + 1) (Fin.snoc (α := fun _ => Fin n) w g)) = (a.factor k : ℝ) ^ 2 * sq (a.left k w) := by
  rw [← sq_mul _ _ (a.reversible k w).2]
  unfold sq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Experiment.left, Fin.init_snoc, Fin.snoc_last]
  rw [Finset.sum_eq_single (a.group k w r)]
  · rw [if_pos rfl]
  · intro g _ hg; rw [if_neg hg.symm]; simp
  · simp

theorem factor_pos (a : Experiment n) (k : ℕ) : (0 : ℝ) < (a.factor k : ℝ) ^ 2 := by
  have h : 1 ≤ a.factor k := (a.reversible k fun _ => (by
    have : Nonempty (Fin n) := by
      by_contra e; exact a.start_ne (funext fun r => (e ⟨r⟩).elim)
    exact this.some)).1
  have : (0 : ℝ) < a.factor k := by exact_mod_cast h
  positivity

theorem some_strip (a : Experiment n) : Nonempty (Fin n) := by
  by_contra e; exact a.start_ne (funext fun r => (e ⟨r⟩).elim)

theorem sum_snoc {k : ℕ} (f : (Fin (k + 1) → Fin n) → ℝ) : ∑ w, f w = ∑ w : Fin k → Fin n, ∑ g, f (Fin.snoc (α := fun _ => Fin n) w g) := by
  rw [← Finset.sum_product', Finset.univ_product_univ]
  refine (Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin n)) _ _ fun p => ?_).symm
  rfl

/-- all the squares after `k` questions -/
noncomputable def total (a : Experiment n) (k : ℕ) : ℝ := ∑ w, sq (a.left k w)

theorem total_succ (a : Experiment n) (k : ℕ) : total a (k + 1) = (a.factor k : ℝ) ^ 2 * total a k := by
  unfold total; rw [sum_snoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => kept a k w

theorem total_pos (a : Experiment n) (k : ℕ) : 0 < total a k := by
  induction k with
  | zero =>
    unfold total
    refine Finset.sum_pos (fun w _ => lt_of_le_of_ne (sq_nonneg _) fun h => a.start_ne (sq_zero.1 h.symm)) ⟨Fin.elim0, Finset.mem_univ _⟩
  | succ k ih => rw [total_succ]; exact mul_pos (factor_pos a k) ih

/-! ## Frequencies -/

theorem frequency_nonneg {k : ℕ} (x : ℕ → ℕ → Fin n) (w : Fin k → Fin n) (N : ℕ) : 0 ≤ frequency x w N := by unfold frequency; positivity

theorem frequency_split {k : ℕ} (x : ℕ → ℕ → Fin n) (w : Fin k → Fin n) (N : ℕ) :
    frequency x w N = ∑ g : Fin n, frequency x (Fin.snoc (α := fun _ => Fin n) w g) N := by
  classical
  unfold frequency
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => x j k) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hj, h⟩, hg⟩
    refine ⟨hj, fun l => ?_⟩
    refine Fin.lastCases ?_ (fun l => ?_) l
    · rw [Fin.snoc_last]; exact hg
    · rw [Fin.snoc_castSucc]; exact h l
  · rintro ⟨hj, h⟩
    refine ⟨⟨hj, fun l => ?_⟩, ?_⟩
    · have := h l.castSucc; rwa [Fin.snoc_castSucc] at this
    · have := h (Fin.last k); rwa [Fin.snoc_last] at this

/-- where Born's rule holds at the end, it holds at every stage -/
theorem at_stage (comes : Series) (h : Born comes) (a : Experiment n) : ∀ k ≤ a.questions, ∀ w : Fin k → Fin n,
    Tendsto (frequency (comes a) w) atTop (𝓝 (sq (a.left k w) / total a k)) := by
  intro k hk
  induction hd : a.questions - k generalizing k with
  | zero =>
    obtain rfl : k = a.questions := by omega
    exact fun w => h a w
  | succ d ih =>
    intro w
    have next := ih (k + 1) (by omega) (by omega)
    have e : (frequency (comes a) w) = fun N => ∑ g : Fin n, frequency (comes a) (Fin.snoc (α := fun _ => Fin n) w g) N := funext fun N => frequency_split _ _ _
    rw [e]
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun g _ => next (Fin.snoc (α := fun _ => Fin n) w g)
    rw [← Finset.sum_div, kept, total_succ, mul_div_mul_left _ _ (factor_pos a k).ne'] at this
    exact this

/-! ## Matchings -/

/-- a sum over one side of a matching is the sum over the other, if what is not matched adds nothing -/
theorem sum_matched {α β : Type} [Fintype α] [Fintype β] (out : α ≃. β) (f : α → ℝ) (g : β → ℝ) (e : ∀ i j, j ∈ out i → g j = f i)
    (ha : ∀ i, out i = none → f i = 0) (hb : ∀ j, out.symm j = none → g j = 0) : ∑ j, g j = ∑ i, f i := by
  classical
  symm
  have some_ : ∀ i, f i ≠ 0 → ∃ j, j ∈ out i := fun i hi => by
    rcases h : out i with _ | j
    · exact absurd (ha i h) hi
    · exact ⟨j, rfl⟩
  refine Finset.sum_bij_ne_zero (fun i _ hi => (some_ i hi).choose) (fun _ _ _ => Finset.mem_univ _) (fun i _ hi i' _ hi' q => ?_) (fun j _ hj => ?_) fun i _ hi => ?_
  · have h1 := (some_ i hi).choose_spec; have h2 := (some_ i' hi').choose_spec
    rw [← q] at h2; exact out.inj h1 h2
  · rcases h : out.symm j with _ | i
    · exact absurd (hb j h) hj
    · have hij : j ∈ out i := (out.mem_iff_mem).1 h
      have hi : f i ≠ 0 := by rw [← e i j hij]; exact hj
      refine ⟨i, Finset.mem_univ _, hi, ?_⟩
      exact Option.mem_unique (some_ i hi).choose_spec hij
  · exact (e i _ (some_ i hi).choose_spec).symm

/-- a matching from a relation that is one to one -/
theorem matching {α β : Type} (R : α → β → Prop) (h1 : ∀ a b b', R a b → R a b' → b = b') (h2 : ∀ a a' b, R a b → R a' b → a = a') :
    ∃ out : α ≃. β, ∀ a b, b ∈ out a ↔ R a b := by
  classical
  have key : ∀ {α β : Type} (R : α → β → Prop), (∀ a b b', R a b → R a b' → b = b') → ∀ a b, b ∈ (if h : ∃ b, R a b then some h.choose else none : Option β) ↔ R a b := by
    intro α β R h1 a b
    constructor
    · intro h
      split_ifs at h with q
      · obtain rfl : q.choose = b := by simpa using h
        exact q.choose_spec
      · simp at h
    · intro h
      rw [dif_pos ⟨b, h⟩]; exact congrArg some (h1 a _ _ (Exists.choose_spec (⟨b, h⟩ : ∃ b, R a b)) h)
  refine ⟨⟨fun a => if h : ∃ b, R a b then some h.choose else none, fun b => if h : ∃ a, R a b then some h.choose else none, fun a b => ?_⟩, fun a b => key R h1 a b⟩
  exact (key (fun b a => R a b) (fun b a a' h h' => h2 a a' b h h') b a).trans (key R h1 a b).symm

theorem same_square {a : Experiment n} {k : ℕ} {b : Experiment m} {l : ℕ} {out : (Fin k → Fin n) ≃. (Fin l → Fin m)} (h : SameLeft a k b l out) :
    ∃ c : ℝ, 0 < c ∧ (∀ i j, j ∈ out i → sq (b.left l j) = c ^ 2 * sq (a.left k i)) ∧ total b l = c ^ 2 * total a k := by
  obtain ⟨na, nb, strip, c, c0, all⟩ := h
  have one : ∀ i j, j ∈ out i → sq (b.left l j) = c ^ 2 * sq (a.left k i) := fun i j hij => by
    obtain ⟨h1, h2, h3⟩ := all i j hij
    unfold sq; rw [Finset.mul_sum]
    refine sum_matched strip (fun r => c ^ 2 * ‖a.left k i r‖ ^ 2) (fun s => ‖b.left l j s‖ ^ 2) (fun r s hs => ?_) (fun r hr => ?_) fun s hs => ?_
    · show ‖b.left l j s‖ ^ 2 = c ^ 2 * ‖a.left k i r‖ ^ 2
      rw [h1 r s hs, norm_mul, mul_pow]; simp
    · show c ^ 2 * ‖a.left k i r‖ ^ 2 = 0
      rw [h2 r hr]; simp
    · show ‖b.left l j s‖ ^ 2 = 0
      rw [h3 s hs]; simp
  refine ⟨c, c0, one, ?_⟩
  unfold total; rw [Finset.mul_sum]
  exact sum_matched out (fun i => c ^ 2 * sq (a.left k i)) (fun j => sq (b.left l j)) one (fun i hi => by
    show c ^ 2 * sq (a.left k i) = 0
    rw [na i hi, sq_zero.2 rfl, mul_zero]) fun j hj => by
    show sq (b.left l j) = 0
    rw [nb j hj, sq_zero.2 rfl]

/-- **Born's rule has the symmetry** -/
theorem born_symmetric (comes : Series) (h : Born comes) : Symmetric comes := by
  intro n m a b k l hk hl out s i j hij
  obtain ⟨c, c0, one, all⟩ := same_square s
  have := (at_stage comes h a k hk i).sub (at_stage comes h b l hl j)
  rwa [one i j hij, all, mul_div_mul_left _ _ (pow_pos c0 2).ne', sub_self] at this

/-! ## One question more -/

theorem one_matrix : (CoherentSum.matrix ([[]] : CoherentSum n)) = 1 := by simp [CoherentSum.matrix, matrix]

/-- an experiment and one question more -/
def extend (a : Experiment n) (S : (Fin a.questions → Fin n) → CoherentSum n) (γ : (Fin a.questions → Fin n) → Fin n → Fin n) (c : ℕ)
    (h : ∀ i, 1 ≤ c ∧ (S i).matrixᴴ * (S i).matrix = (c : ℂ) ^ 2 • 1) : Experiment n where
  start := a.start
  start_ne := a.start_ne
  questions := a.questions + 1
  does k i := if e : k = a.questions then S fun x => i (x.cast e.symm) else a.does k i
  group k i := if e : k = a.questions then γ fun x => i (x.cast e.symm) else a.group k i
  factor k := if k = a.questions then c else a.factor k
  reversible k i := by
    by_cases e : k = a.questions
    · simp only [e, dif_pos, if_pos]; exact h _
    · simp only [e, dif_neg, if_neg, not_false_eq_true]; exact a.reversible k i

section extend
variable (a : Experiment n) (S : (Fin a.questions → Fin n) → CoherentSum n) (γ : (Fin a.questions → Fin n) → Fin n → Fin n) (c : ℕ)
    (h : ∀ i, 1 ≤ c ∧ (S i).matrixᴴ * (S i).matrix = (c : ℂ) ^ 2 • 1)

theorem extend_before : ∀ k ≤ a.questions, ∀ i, (extend a S γ c h).left k i = a.left k i := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro hk i
    have ne : k ≠ a.questions := by omega
    funext r
    show (if (extend a S γ c h).group k (Fin.init i) r = i (Fin.last k) then (((extend a S γ c h).does k (Fin.init i)).matrix *ᵥ (extend a S γ c h).left k (Fin.init i)) r else 0) = _
    rw [ih (by omega)]
    simp only [extend, dif_neg ne]; rfl

theorem extend_last (i : Fin (a.questions + 1) → Fin n) (r : Fin n) :
    (extend a S γ c h).left (a.questions + 1) i r = if γ (Fin.init i) r = i (Fin.last _) then ((S (Fin.init i)).matrix *ᵥ a.left a.questions (Fin.init i)) r else 0 := by
  show (if (extend a S γ c h).group a.questions (Fin.init i) r = i (Fin.last _) then (((extend a S γ c h).does a.questions (Fin.init i)).matrix *ᵥ (extend a S γ c h).left a.questions (Fin.init i)) r else 0) = _
  rw [extend_before a S γ c h _ le_rfl]
  simp only [extend, dif_pos]; rfl
end extend

/-- an experiment cut off after `k` questions -/
def cut (a : Experiment n) (k : ℕ) : Experiment n := { a with questions := k }
theorem cut_left (a : Experiment n) (k : ℕ) : ∀ l i, (cut a k).left l i = a.left l i := by
  intro l; induction l with
  | zero => intro _; rfl
  | succ l ih => intro i; funext r; show (if a.group l _ r = _ then ((a.does l _).matrix *ᵥ (cut a k).left l _) r else 0) = _; rw [ih]; rfl

/-- **what leaves nothing does not occur,** if outcomes have the symmetry -/
theorem nothing_left (comes : Series) (sym : Symmetric comes) (a : Experiment n) (k : ℕ) (hk : k ≤ a.questions) (w : Fin k → Fin n) (z0 : a.left k w = 0) :
    Tendsto (frequency (comes a) w) atTop (𝓝 0) := by
  classical
  obtain ⟨t⟩ := some_strip a
  -- a question that asks nothing: every strip is in the group `t`
  let y := extend (cut a k) (fun _ => [[]]) (fun _ _ => t) 1 fun _ => ⟨le_rfl, by rw [one_matrix]; simp⟩
  have y0 : ∀ i, y.left k i = a.left k i := fun i => (extend_before (cut a k) _ _ _ _ k le_rfl i).trans (cut_left a k k i)
  have y1 : ∀ (i : Fin (k + 1) → Fin n), y.left (k + 1) i = if t = i (Fin.last k) then a.left k (Fin.init i) else 0 := fun i => by
    funext r
    refine (extend_last (cut a k) (fun _ => [[]]) (fun _ _ => t) 1 _ i r).trans ?_
    rw [one_matrix, one_mulVec]
    show (if t = i (Fin.last k) then (cut a k).left k (Fin.init i) r else 0) = _
    rw [cut_left]; split_ifs <;> rfl
  -- the outcome `w` of the one has the same frequency as each of its continuations in the other
  have each : ∀ g, Tendsto (fun N => frequency (comes a) w N - frequency (comes y) (Fin.snoc (α := fun _ => Fin n) w g) N) atTop (𝓝 0) := fun g => by
    obtain ⟨out, ho⟩ := matching (fun (u : Fin k → Fin n) (v : Fin (k + 1) → Fin n) => (u = w ∧ v = Fin.snoc (α := fun _ => Fin n) w g) ∨ (u ≠ w ∧ a.left k u ≠ 0 ∧ v = Fin.snoc (α := fun _ => Fin n) u t))
      (by rintro u v v' (⟨h, rfl⟩ | ⟨h, -, rfl⟩) (⟨h', rfl⟩ | ⟨h', -, rfl⟩) <;> first | rfl | exact absurd h h' | exact absurd h' h)
      (by
        rintro u u' v (⟨rfl, rfl⟩ | ⟨h, l, rfl⟩) (⟨h', q⟩ | ⟨h', l', q⟩)
        · exact h'.symm
        · have := congrArg Fin.init q; simp only [Fin.init_snoc] at this; exact this
        · have := congrArg Fin.init q; simp only [Fin.init_snoc] at this; rw [h', this]
        · have := congrArg Fin.init q; simp only [Fin.init_snoc] at this; exact this)
    refine sym a y k (k + 1) hk le_rfl out ⟨fun u hu => ?_, fun v hv => ?_, PEquiv.refl _, 1, one_pos, fun u v huv => ⟨fun r s hs => ?_, fun r hr => by simp at hr, fun s hs => by simp at hs⟩⟩ w _ ((ho _ _).2 (Or.inl ⟨rfl, rfl⟩))
    · by_contra l
      have : u ≠ w := fun e => l (by rw [e, z0])
      have := (ho u _).2 (Or.inr ⟨this, l, rfl⟩)
      rw [hu] at this; simp at this
    · by_contra l
      rw [y1] at l
      split_ifs at l with ht
      · have ne : Fin.init v ≠ w := fun e => l (by rw [e, z0])
        have := (ho (Fin.init v) v).2 (Or.inr ⟨ne, l, by rw [ht]; exact (Fin.snoc_init_self v).symm⟩)
        have := out.mem_iff_mem.2 this
        rw [hv] at this; simp at this
      · exact l rfl
    · obtain rfl : r = s := by simpa using hs
      rcases (ho u v).1 huv with ⟨rfl, rfl⟩ | ⟨-, -, rfl⟩
      · rw [y1, Fin.init_snoc, z0]; simp
      · rw [y1, Fin.init_snoc, Fin.snoc_last, if_pos rfl]; simp
  -- and as itself, recorded in the other before the question
  have same : Tendsto (fun N => frequency (comes a) w N - frequency (comes y) w N) atTop (𝓝 0) :=
    sym a y k k hk (Nat.le_succ k) (PEquiv.refl _) ⟨fun u hu => by simp at hu, fun v hv => by simp at hv, PEquiv.refl _, 1, one_pos, fun u v huv => by
      obtain rfl : u = v := by simpa using huv
      exact ⟨fun r s hs => by obtain rfl : r = s := by simpa using hs
                              rw [y0]; simp, fun r hr => by simp at hr, fun s hs => by simp at hs⟩⟩ w w (by simp)
  have sum := (tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun g _ => each g).sub same
  simp only [Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have e : ∀ N, (n : ℝ) * frequency (comes a) w N - ∑ g, frequency (comes y) (Fin.snoc (α := fun _ => Fin n) w g) N - (frequency (comes a) w N - frequency (comes y) w N) = ((n : ℝ) - 1) * frequency (comes a) w N := fun N => by
    rw [← frequency_split]; ring
  simp only [e] at sum
  -- with one strip only, every outcome leaves something
  have two : (n : ℝ) - 1 ≠ 0 := by
    intro h
    obtain rfl : n = 1 := by have : (n : ℝ) = 1 := by linarith
                             exact_mod_cast this
    have : total a k = sq (a.left k w) := by unfold total; exact Fintype.sum_subsingleton _ w
    exact (total_pos a k).ne' (by rw [this, z0, sq_zero.2 rfl])
  have := sum.const_mul ((n : ℝ) - 1)⁻¹
  simpa [← mul_assoc, inv_mul_cancel₀ two] using this

end Paper50.Bridge
