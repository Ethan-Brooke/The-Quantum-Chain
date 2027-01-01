/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Rings

/-!
**A system that meets the four conditions is the minimal model.**

The averaging is over the model's own runs. The conditions are said of single steps and of two readings at a time, with no families and no adding up, and nothing but this set of files and Mathlib stands under the theorem.
-/

set_option autoImplicit false

open Matrix Complex

namespace Forcing

open Minimal.Stages

variable {S : Type} [Fintype S] [DecidableEq S] {C : System S} [Movers] {n : ℕ}

/-- a run of the model that some steps of the system do -/
def Own (C : System S) (e : S ≃ Fin n × Bool) (u : Run n) : Prop := ∃ v, ∀ x, shown e (C.reads (C.go v x)) = Minimal.Stages.run u (shown e (C.reads x))

omit [Fintype S] [DecidableEq S] in
theorem own_nil (e : S ≃ Fin n × Bool) : Own C e [] := ⟨[], fun _ => rfl⟩
theorem own_append {e : S ≃ Fin n × Bool} {u u' : Run n} (h : Own C e u) (h' : Own C e u') : Own C e (u ++ u') := by
  obtain ⟨v, hv⟩ := h; obtain ⟨v', hv'⟩ := h'
  exact ⟨v ++ v', fun x => by rw [go_append, hv', hv, run_append]⟩

theorem knocked (x : Reading n) : Minimal.Stages.run (knock n) x = fun a => Simple.turn (x a) := by
  have h : Minimal.Stages.vec (Minimal.Stages.run (knock n) x) = Minimal.Stages.vec fun a => Simple.turn (x a) := by
    rw [vec_run, mat1_knock]; funext r; simp only [smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Minimal.Stages.vec]; exact (Simple.val_turn _).symm
  exact vec_injective h

/-! ### Added up over a whole set of moves -/

/-- Take some unitary matrices, finitely many, closed under one after another, and let only the multiples of 1 go with all of them. Added up, each weighted by what it has alike with `Z`, they give `Z` back -/
theorem added_up (hn : 0 < n) (G : Finset (Matrix (Fin n) (Fin n) ℂ)) (uni : ∀ g ∈ G, gᴴ * g = 1) (mul : ∀ h ∈ G, ∀ g ∈ G, h * g ∈ G)
    (op : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∀ g ∈ G, g * M = M * g) → ∃ c : ℂ, M = c • 1) (Z : Matrix (Fin n) (Fin n) ℂ) :
    (n : ℂ) • ∑ g ∈ G, (gᴴ * Z).trace • g = (G.card : ℂ) • Z := by
  classical
  have avg : ∀ b d : Fin n, ∑ g ∈ G, g * Matrix.single b d (1 : ℂ) * gᴴ = ((G.card : ℂ) * (if b = d then 1 else 0) / n) • 1 := fun b d => by
    set C := ∑ g ∈ G, g * Matrix.single b d (1 : ℂ) * gᴴ with hC
    have go : ∀ h ∈ G, h * C * hᴴ = C := fun h hh => by
      have inj : Set.InjOn (fun g => h * g) G := fun x _ y _ e => by
        have := congrArg (fun z => hᴴ * z) e; simpa [← Matrix.mul_assoc, uni h hh] using this
      have im : G.image (fun g => h * g) = G := Finset.eq_of_subset_of_card_le (fun x hx => by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx; exact mul h hh g hg) (by rw [Finset.card_image_of_injOn inj])
      conv_rhs => rw [hC, ← im, Finset.sum_image inj]
      rw [hC, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by simp only [conjTranspose_mul, Matrix.mul_assoc]
    obtain ⟨c, hc⟩ := op C fun g hg => by
      have := go g hg
      calc g * C = g * C * (gᴴ * g) := by rw [uni g hg, Matrix.mul_one]
        _ = g * C * gᴴ * g := by simp only [Matrix.mul_assoc]
        _ = C * g := by rw [this]
    have tr : C.trace = (G.card : ℂ) * (if b = d then 1 else 0) := by
      rw [hC, Matrix.trace_sum, Finset.sum_congr rfl fun g hg => by rw [Matrix.trace_mul_cycle, uni g hg, Matrix.one_mul]]
      rw [Finset.sum_const, nsmul_eq_mul]
      by_cases e : b = d
      · subst e; simp
      · simp [e]
    have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hc]; congr 1
    rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at tr
    rw [← tr]; field_simp
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  ext a b
  have entry : ∀ c d : Fin n, ∑ g ∈ G, g a b * star (g c d) = (G.card : ℂ) * (if b = d then 1 else 0) / n * (if a = c then 1 else 0) := fun c d => by
    have := congrFun (congrFun (avg b d) a) c
    rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single d (fun x _ hx => by simp [Matrix.mul_apply, Ne.symm hx]) (by simp)]
    simp [Matrix.mul_apply, Matrix.single_apply]
  rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have ex : ∀ g : Matrix (Fin n) (Fin n) ℂ, ((gᴴ * Z).trace • g) a b = ∑ d, ∑ c, Z c d * (g a b * star (g c d)) := fun g => by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [conjTranspose_apply]; ring
  simp only [ex]
  rw [Finset.sum_comm]
  have inner : ∀ d, ∑ g ∈ G, ∑ c, Z c d * (g a b * star (g c d)) = ∑ c, Z c d * ((G.card : ℂ) * (if b = d then 1 else 0) / n * (if a = c then 1 else 0)) := fun d => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum, entry]
  simp only [inner]
  rw [Finset.sum_eq_single b (fun d _ hd => by simp [Ne.symm hd]) (by simp), Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp; field_simp

/-! ### One measure between marks leaves only multiples of 1 between rings -/

/-- a ring's number from its two marks -/
def part (b : Bool) : ℂ := if b then I else 1

omit [Fintype S] [DecidableEq S] [Movers] in
theorem vec_from_marks (e : S ≃ Fin n × Bool) (o : S → Bool) (r : Fin n) : Minimal.Stages.vec (shown e o) r = ∑ b : Bool, part b * (sg (o (e.symm (r, b))) : ℂ) := by
  have two : ∀ p q : Bool, Simple.val (p, q) = part true * (sg q : ℂ) + part false * (sg p : ℂ) := fun p q => by cases p <;> cases q <;> simp [part, Simple.val, sg] <;> ring
  rw [Fintype.sum_bool]; exact two _ _

theorem only_multiples (h1 : NothingLost C) (every : ∀ o, ∃ x, C.reads x = o) (h3 : OneMeasure C) {w : List C.Step} (h4 : HalfWay C w) (e : S ≃ Fin n × Bool)
    (he : ∀ x, shown e (C.reads (C.go w x)) = fun a => Simple.turn (shown e (C.reads x) a)) (M : Matrix (Fin n) (Fin n) ℂ) (hc : ∀ u, Own C e u → mat1 u * M = M * mat1 u) : ∃ c : ℂ, M = c • 1 := by
  -- first a matrix that is its own reverse
  have herm : ∀ M : Matrix (Fin n) (Fin n) ℂ, Mᴴ = M → (∀ u, Own C e u → mat1 u * M = M * mat1 u) → ∃ c : ℂ, M = c • 1 := fun M hM hc => by
    have hMe : ∀ a b, star (M a b) = M b a := fun a b => by rw [← conjTranspose_apply, hM]
    let A : S → S → ℝ := fun p q => (star (part (e p).2) * M (e p).1 (e q).1 * part (e q).2).re
    have value : ∀ o o' : S → Bool, table A o o' = (star (Minimal.Stages.vec (shown e o)) ⬝ᵥ (M *ᵥ Minimal.Stages.vec (shown e o'))).re := fun o o' => by
      unfold table
      rw [← Equiv.sum_comp e.symm]
      simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [← Equiv.sum_comp e.symm (fun q => A _ q * _ * _), Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun r' _ => ?_
      simp only [vec_from_marks, Fintype.sum_bool, A, Equiv.apply_symm_apply, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    have symm : ∀ p q, A p q = A q p := fun p q => by
      show (star (part (e p).2) * M (e p).1 (e q).1 * part (e q).2).re = (star (part (e q).2) * M (e q).1 (e p).1 * part (e p).2).re
      rw [← hMe (e p).1 (e q).1, ← Complex.conj_re, ← Complex.star_def, star_mul', star_mul', star_star]
      congr 1; ring
    obtain ⟨c, hA⟩ := h3 A symm fun s x y => by
      obtain ⟨u, hu⟩ := steps_are_runs h1 every h4 e he [s]
      have hu' : ∀ x, shown e (C.reads (C.does s x)) = Minimal.Stages.run u (shown e (C.reads x)) := hu
      rw [value, value, hu', hu', vec_run, vec_run, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← hc u ⟨[s], hu⟩, ← Matrix.mul_assoc, mat1_unitary, Matrix.one_mul]
    have at_ : ∀ r b r' b', A (e.symm (r, b)) (e.symm (r', b')) = (star (part b) * M r r' * part b').re := fun r b r' b' => by simp only [A, Equiv.apply_symm_apply]
    refine ⟨((c : ℝ) : ℂ), ?_⟩
    ext a b
    by_cases ab : a = b
    · subst ab
      have d := hA (e.symm (a, false)) (e.symm (a, false)); rw [at_, if_pos rfl] at d
      have im : (M a a).im = 0 := by have := congrArg Complex.im (hMe a a); simp at this; linarith
      rw [Matrix.smul_apply, one_apply_eq]
      apply Complex.ext
      · simpa [part] using d
      · simp [im]
    · have ne : ∀ x y, e.symm (a, x) ≠ e.symm (b, y) := fun x y h => ab (congrArg Prod.fst (e.symm.injective h))
      have u := hA (e.symm (a, false)) (e.symm (b, false)); have v := hA (e.symm (a, false)) (e.symm (b, true))
      rw [at_, if_neg (ne _ _)] at u v
      rw [Matrix.smul_apply, one_apply_ne ab, smul_zero]
      simp [part] at u v
      exact Complex.ext u v
  have hc' : ∀ u, Own C e u → mat1 u * Mᴴ = Mᴴ * mat1 u := fun u hu => by
    have h := congrArg conjTranspose (hc u hu)
    rw [conjTranspose_mul, conjTranspose_mul] at h
    have x := mat1_unitary u
    have x' : mat1 u * (mat1 u)ᴴ = 1 := mul_eq_one_comm.1 x
    calc mat1 u * Mᴴ = mat1 u * (Mᴴ * (mat1 u)ᴴ) * mat1 u := by rw [Matrix.mul_assoc, Matrix.mul_assoc, x, Matrix.mul_one]
      _ = Mᴴ * mat1 u := by rw [h, ← Matrix.mul_assoc, x', Matrix.one_mul]
  obtain ⟨c, h1⟩ := herm (M + Mᴴ) (by rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]) fun u hu => by rw [Matrix.mul_add, Matrix.add_mul, hc u hu, hc' u hu]
  obtain ⟨d, h2⟩ := herm (Complex.I • (Mᴴ - M)) (by
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]) fun u hu => by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hc u hu, hc' u hu]
  refine ⟨(c + Complex.I * d) / 2, ?_⟩
  ext a b
  have x := congrFun (congrFun h1 a) b
  have y := congrFun (congrFun h2 a) b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at x y ⊢
  linear_combination (1 / 2) * x + (Complex.I / 2) * y - (1 / 2) * (Mᴴ a b - M a b) * Complex.I_mul_I

/-! ### All that the model does, the system does -/

theorem finitely_many : (Set.range (mat1 (n := n))).Finite := by
  classical
  let F : (Reading n → Reading n) → Matrix (Fin n) (Fin n) ℂ := fun f => if h : ∃ u : Run n, Minimal.Stages.run u = f then mat1 h.choose else 0
  refine Set.Finite.subset (Set.finite_range F) ?_
  rintro _ ⟨u, rfl⟩
  have h : ∃ u' : Run n, Minimal.Stages.run u' = Minimal.Stages.run u := ⟨u, rfl⟩
  refine ⟨Minimal.Stages.run u, ?_⟩
  simp only [F, dif_pos h]
  exact mat1_of_run fun x => congrFun h.choose_spec x

/-- **Some number of times over, any merged runs of the model are merged steps of the system** -/
theorem does_all (hn : 0 < n) (h1 : NothingLost C) (every : ∀ o, ∃ x, C.reads x = o) (h3 : OneMeasure C) {w : List C.Step} (h4 : HalfWay C w) (e : S ≃ Fin n × Bool)
    (he : ∀ x, shown e (C.reads (C.go w x)) = fun a => Simple.turn (shown e (C.reads x) a)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ T : Merged n, ∃ S' : Merged n, (∀ u ∈ S', Own C e u) ∧ mat S' = (k : ℂ) • mat T := by
  classical
  have fin : (mat1 '' {u : Run n | Own C e u}).Finite := finitely_many.subset (by rintro _ ⟨u, _, rfl⟩; exact ⟨u, rfl⟩)
  set G := fin.toFinset with hG
  have mem : ∀ g, g ∈ G ↔ ∃ u, Own C e u ∧ mat1 u = g := fun g => by simp [hG]
  have key := added_up hn G (fun g hg => by obtain ⟨u, _, rfl⟩ := (mem g).1 hg; exact mat1_unitary u) (fun h hh g hg => by
      obtain ⟨u, hu, rfl⟩ := (mem h).1 hh; obtain ⟨u', hu', rfl⟩ := (mem g).1 hg
      exact (mem _).2 ⟨_, own_append hu' hu, mat1_append _ _⟩)
    fun M hM => only_multiples h1 every h3 h4 e he M fun u hu => hM _ ((mem _).2 ⟨u, hu, rfl⟩)
  refine ⟨G.card, Finset.card_pos.2 ⟨mat1 [], (mem _).2 ⟨[], own_nil e, rfl⟩⟩, fun T => ?_⟩
  let N : AddSubmonoid (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {B | ∃ S' : Merged n, (∀ u ∈ S', Own C e u) ∧ mat S' = B}
      add_mem' := by
        rintro _ _ ⟨S', h, rfl⟩ ⟨S'', h', rfl⟩
        exact ⟨S' ++ S'', fun u hu => (List.mem_append.1 hu).elim (h u) (h' u), mat_append S' S''⟩
      zero_mem' := ⟨[], fun u hu => by simp at hu, by simp [mat]⟩ }
  have kn : Own C e (knock n) := ⟨w, fun x => by rw [he]; exact (knocked _).symm⟩
  have turn : ∀ B ∈ N, Complex.I • B ∈ N := by
    rintro _ ⟨S', h, rfl⟩
    refine ⟨S'.map (· ++ Minimal.Stages.knock n), fun u hu => ?_, ?_⟩
    · obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu; exact own_append (h u' hu') kn
    · clear h
      induction S' with
      | nil => simp [mat]
      | cons u S' ih =>
        have c : ∀ (u : Run n) V, mat (u :: V) = mat1 u + mat V := fun u V => by simp [mat]
        rw [List.map_cons, c, c, ih, mat1_append, mat1_knock, Matrix.smul_mul, Matrix.one_mul, smul_add]
  have neg : ∀ B ∈ N, -B ∈ N := fun B hB => by
    have := turn _ (turn _ hB); rwa [smul_smul, Complex.I_mul_I, neg_one_smul] at this
  have whole' : ∀ (z : ℤ) (B), B ∈ N → (z : ℂ) • B ∈ N := fun z B hB => by
    obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
    · have := N.nsmul_mem hB m; rwa [← Nat.cast_smul_eq_nsmul ℂ] at this
    · have := neg _ (N.nsmul_mem hB m); rw [← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul] at this; simpa using this
  have gauss : ∀ (z : GaussianInt) (B), B ∈ N → GaussianInt.toComplex z • B ∈ N := fun z B hB => by
    rw [GaussianInt.toComplex_def, add_smul, mul_comm, mul_smul]
    exact N.add_mem (whole' _ _ hB) (turn _ (whole' _ _ hB))
  show (G.card : ℂ) • mat T ∈ N
  rw [← key]
  have := N.nsmul_mem (N.sum_mem (t := G) (f := fun g => (gᴴ * mat T).trace • g) fun g hg => ?_) n
  · rwa [← Nat.cast_smul_eq_nsmul ℂ] at this
  · obtain ⟨u, hu, rfl⟩ := (mem g).1 hg
    obtain ⟨Z, hZ⟩ := mat_whole T
    have tr : ((mat1 u)ᴴ * mat T).trace = GaussianInt.toComplex (((whole u)ᴴ * Z).trace) := by
      rw [← hZ, ← whole_is u]
      simp only [Matrix.trace, Matrix.mul_apply, Matrix.diag_apply, conjTranspose_apply, map_apply, map_sum, map_mul, GaussianInt.toComplex_star]
      rfl
    rw [tr]
    exact gauss _ _ ⟨[u], fun v hv => by simp at hv; exact hv ▸ hu, by simp [mat]⟩

/-- **Every share is had.** For every event of the model there is one made of the system's own steps alone, that has the same share in every state -/
theorem every_share {e : S ≃ Fin n × Bool} {k : ℕ} (hk : 1 ≤ k) (all : ∀ T : Merged n, ∃ S' : Merged n, (∀ u ∈ S', Own C e u) ∧ mat S' = (k : ℂ) • mat T) (N : ℕ) (E : Event n) :
    ∃ E' : Event n, (∀ S' ∈ E', ∀ u ∈ S', Own C e u) ∧ ∀ F : State n, share (k ^ 2 * N) E' F = share N E F := by
  choose f hf hm using all
  refine ⟨E.map f, fun S' hS u hu => by obtain ⟨T, _, rfl⟩ := List.mem_map.1 hS; exact hf T u hu, fun F => ?_⟩
  have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have w : weigh (E.map f) = ((k : ℂ) ^ 2) • weigh E := by
    unfold weigh
    induction E with
    | nil => simp
    | cons T E ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, hm, smul_add, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 2; simp [pow_two]
  have a : asks (k ^ 2 * N) (E.map f) = asks N E := by
    rw [asks, asks, w, smul_smul]; congr 1; push_cast
    by_cases N0 : (N : ℂ) = 0
    · simp [N0]
    · field_simp
  have := Simple.share_is (Movers.mv n) (k ^ 2 * N) (E.map f) F
  have h' := Simple.share_is (Movers.mv n) N E F
  have q : Simple.A (Movers.mv n) (k ^ 2 * N) (E.map f) = Simple.A (Movers.mv n) N E := a
  rw [q, ← h'] at this
  exact_mod_cast this

/-- **What the four conditions force.** Take any system of finitely many on-off marks. (1) No step loses anything: two states stay as much alike as they were. (2) Any reading can be reached from any state.
(3) How much alike two readings are is, up to scale, the only comparison that no step changes. (4) Turning every mark over can be done in two alike goes, by steps that go with every step.
Then its marks are the outputs of `n` rings, and half way over is the turn. Every step of it is a run of the model's page. And every event of the model has one made of the system's own steps, with the same share in every state -/
theorem forced (h1 : NothingLost C) (h2 : AllReached C) (h3 : OneMeasure C) (h4 : ∃ w, HalfWay C w) (some : Nonempty S) :
    ∃ (n : ℕ) (e : S ≃ Fin n × Bool), 0 < n ∧ (∃ w, ∀ x, shown e (C.reads (C.go w x)) = fun a => Simple.turn (shown e (C.reads x) a)) ∧
      (∀ s, ∃ u : Run n, ∀ x, shown e (C.reads (C.does s x)) = Minimal.Stages.run u (shown e (C.reads x))) ∧
      (∀ x y : Reading n, ∃ u, Own C e u ∧ Minimal.Stages.run u x = y) ∧
      ∃ k : ℕ, 1 ≤ k ∧ ∀ (N : ℕ) (E : Event n), ∃ E' : Event n, (∀ S' ∈ E', ∀ u ∈ S', Own C e u) ∧ ∀ F : State n, share (k ^ 2 * N) E' F = share N E F := by
  obtain ⟨w, hw⟩ := h4
  have every := every_reading h2
  obtain ⟨n, e, he⟩ := rings h1 every hw
  have hn : 0 < n := by obtain ⟨p⟩ := some; exact Nat.pos_of_ne_zero fun h => by subst h; exact (e p).1.elim0
  obtain ⟨k, hk, all⟩ := does_all hn h1 every h3 hw e he
  refine ⟨n, e, hn, ⟨w, he⟩, fun s => steps_are_runs h1 every hw e he [s], fun x y => ?_, k, hk, fun N E => every_share hk all N E⟩
  obtain ⟨o, rfl⟩ := shown_all e x; obtain ⟨o', rfl⟩ := shown_all e y
  obtain ⟨a, rfl⟩ := every o
  obtain ⟨v, rfl⟩ := h2.2 a o'
  obtain ⟨u, hu⟩ := steps_are_runs h1 every hw e he v
  exact ⟨u, ⟨v, hu⟩, (hu a).symm⟩

end Forcing
#print axioms Forcing.forced
