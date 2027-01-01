/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import GridOfAnswers
import MeterTrials
import Mathlib.Algebra.BigOperators.Finprod

/-!
**Raw, it runs through the whole grid. One record puts it at one place.**

`GridOfAnswers.lean` has the places: the answers added up. Here is the thing on them. With nothing recorded it takes every run at once, and the runs that get to one place are added there. It is done by lines of the minimal page, on rings that stand two to a place.
Then the trial's one meter, of `MinimalMeter.lean`, with a slot for each place: just one place is recorded, for one ε.
-/

set_option autoImplicit false

open Matrix Complex

namespace Minimal

open Simple (Bits turn Step step steps score self done Joined zs Ms)
open Three (along)

variable {d : ℕ} (w : Fin d → Fin 3 → ℝ)

/-! ## 1. Every run at once -/

/-- the table of an answer: the question's yes, or its no -/
noncomputable def ans (h : Fin d × Bool) : Matrix (Fin 2) (Fin 2) ℂ := if h.2 then along (w h.1) else 1 - along (w h.1)

/-- **a hop, of what is at every place at once:** the yes part goes one step on along the axis, and the no part one step back -/
noncomputable def hopOn (a : Fin d) (ψ : (Fin d → ℤ) → Fin 2 → ℂ) : (Fin d → ℤ) → Fin 2 → ℂ := fun t => ans w (a, true) *ᵥ ψ (t - Pi.single a 1) + ans w (a, false) *ᵥ ψ (t + Pi.single a 1)

/-- begun at home with its two rings as `s`, and hopped along the axes of the list. Nothing is recorded on the way -/
noncomputable def raw (s : Fin 2 → ℂ) : List (Fin d) → (Fin d → ℤ) → Fin 2 → ℂ
  | [] => fun t => if t = 0 then s else 0
  | a :: L => hopOn w a (raw s L)

/-- every run there is along those axes: a yes or a no to each -/
def runs : List (Fin d) → List (Run d)
  | [] => [[]]
  | a :: L => (runs L).map (fun r => (a, true) :: r) ++ (runs L).map fun r => (a, false) :: r

/-- what a run does to the two rings, answer after answer -/
noncomputable def weight : Run d → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | h :: r => ans w h * weight r

theorem how_many_runs (L : List (Fin d)) : (runs L).length = 2 ^ L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [runs, List.length_append, List.length_map, List.length_map, ih, List.length_cons, pow_succ]; ring

/-- **1. Raw, it takes every run at once, and the runs that get to one place are added there.** What is at a place is the sum over the runs whose tally it is -/
theorem all_its_runs (s : Fin 2 → ℂ) (L : List (Fin d)) : ∀ t, raw w s L t = ((runs L).map fun r => if tally r = t then weight w r *ᵥ s else 0).sum := by
  induction L with
  | nil => intro t; by_cases h : t = 0 <;> simp [raw, runs, tally, weight, h, eq_comm]
  | cons a L ih =>
    intro t
    have push : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (l : List (Fin 2 → ℂ)), A *ᵥ l.sum = (l.map fun v => A *ᵥ v).sum := fun A l => by
      induction l with
      | nil => simp
      | cons v l ih => simp [mulVec_add, ih]
    rw [raw, hopOn, ih, ih, push, push, runs, List.map_append, List.sum_append]
    simp only [List.map_map]
    congr 1
    · congr 1; refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp, tally, weight, if_true]
      by_cases h : tally r = t - Pi.single a 1
      · rw [if_pos h, if_pos (by rw [h]; abel), mulVec_mulVec]
      · rw [if_neg h, if_neg fun e => h (by rw [← e]; abel), mulVec_zero]
    · congr 1; refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp, tally, weight, Bool.false_eq_true, if_false]
      by_cases h : tally r = t + Pi.single a 1
      · rw [if_pos h, if_pos (by rw [h]; abel), mulVec_mulVec]
      · rw [if_neg h, if_neg fun e => h (by rw [← e]; abel), mulVec_zero]

/-- **2. It reaches no farther than it has hopped** -/
theorem no_farther (s : Fin 2 → ℂ) (L : List (Fin d)) : ∀ t, raw w s L t ≠ 0 → ∀ a, |t a| ≤ L.length := by
  induction L with
  | nil => intro t h a; by_cases e : t = 0 <;> simp_all [raw]
  | cons b L ih =>
    intro t h a
    have : raw w s L (t - Pi.single b 1) ≠ 0 ∨ raw w s L (t + Pi.single b 1) ≠ 0 := by
      by_contra c; push Not at c; exact h (by rw [raw, hopOn, c.1, c.2, mulVec_zero, mulVec_zero, add_zero])
    rw [List.length_cons]
    have q : ∀ z : ℤ, (Pi.single b z : Fin d → ℤ) a = 0 ∨ (Pi.single b z : Fin d → ℤ) a = z := fun z => by by_cases e : a = b <;> simp [Pi.single_apply, e]
    rcases this with u | u <;> have v := ih _ u a <;> rcases q 1 with e | e <;> simp only [Pi.sub_apply, Pi.add_apply, e] at v <;> rw [abs_le] at v ⊢ <;> push_cast <;> constructor <;> omega

/-- how much is there -/
def sz (v : Fin 2 → ℂ) : ℝ := ∑ i, normSq (v i)

theorem parts {u : Fin 3 → ℝ} (h : u ⬝ᵥ u = 1) (v v' : Fin 2 → ℂ) : sz (along u *ᵥ v + (1 - along u) *ᵥ v') = sz (along u *ᵥ v) + sz ((1 - along u) *ᵥ v') ∧ sz (along u *ᵥ v) + sz ((1 - along u) *ᵥ v) = sz v := by
  have s : ∀ x : Fin 2 → ℂ, ((sz x : ℝ) : ℂ) = star x ⬝ᵥ x := fun x => by
    simp only [sz, dotProduct, Pi.star_apply]; push_cast; refine Finset.sum_congr rfl fun i _ => ?_; rw [normSq_eq_conj_mul_self]; rfl
  have t := Three.along_twice h
  have a := Three.along_adj u
  have pq : (along u) * (1 - along u) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, t, sub_self]
  have qp : (1 - along u) * along u = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, t, sub_self]
  have qa : (1 - along u)ᴴ = 1 - along u := by rw [conjTranspose_sub, conjTranspose_one, a]
  have qq : (1 - along u) * (1 - along u) = 1 - along u := by rw [Matrix.mul_sub, Matrix.mul_one, qp, sub_zero]
  have mv : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ), star (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = star x ⬝ᵥ ((Aᴴ * B) *ᵥ y) := fun A B x y => by rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  constructor
  · have : ((sz (along u *ᵥ v + (1 - along u) *ᵥ v') : ℝ) : ℂ) = ((sz (along u *ᵥ v) + sz ((1 - along u) *ᵥ v') : ℝ) : ℂ) := by
      push_cast; rw [s, s, s, star_add, add_dotProduct, dotProduct_add, dotProduct_add, mv _ (1 - along u) v v', mv (1 - along u) (along u) v' v, a, qa, pq, qp, zero_mulVec, zero_mulVec, dotProduct_zero, dotProduct_zero]; ring
    exact_mod_cast this
  · have : ((sz (along u *ᵥ v) + sz ((1 - along u) *ᵥ v) : ℝ) : ℂ) = ((sz v : ℝ) : ℂ) := by
      push_cast; rw [s, s, s, mv, mv, a, qa, t, qq, ← dotProduct_add, ← add_mulVec, add_sub_cancel, one_mulVec]
    exact_mod_cast this

theorem sz_zero : sz 0 = 0 := by simp [sz]

theorem finite_places (s : Fin 2 → ℂ) (L : List (Fin d)) : {t | raw w s L t ≠ 0}.Finite :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(L.length : ℤ)) L.length).finite_toSet.subset fun t h =>
    Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun a => Finset.mem_Icc.2 (abs_le.1 (no_farther w s L t h a)))

/-- **3. Nothing is lost.** Over all the places there is as much as there was at home -/
theorem nothing_is_lost (unit : ∀ a, w a ⬝ᵥ w a = 1) (s : Fin 2 → ℂ) (L : List (Fin d)) : ∑ᶠ t, sz (raw w s L t) = sz s := by
  induction L with
  | nil => rw [finsum_eq_single _ (0 : Fin d → ℤ) fun t h => by simp [raw, h, sz_zero]]; simp [raw]
  | cons a L ih =>
    have fin : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, (Function.support fun t => sz (A *ᵥ raw w s L t)).Finite := fun A => (finite_places w s L).subset fun t h e => h (by
      show sz (A *ᵥ raw w s L t) = 0; rw [e, mulVec_zero, sz_zero])
    have e1 : ∀ t, sz (raw w s (a :: L) t) = sz (along (w a) *ᵥ raw w s L (t - Pi.single a 1)) + sz ((1 - along (w a)) *ᵥ raw w s L (t + Pi.single a 1)) := fun t => by
      rw [raw, hopOn]; simp only [ans, if_true, Bool.false_eq_true, if_false]; exact (parts (unit a) _ _).1
    have sh : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin d → ℤ), ∑ᶠ t, sz (A *ᵥ raw w s L (t + c)) = ∑ᶠ t, sz (A *ᵥ raw w s L t) := fun A c => finsum_comp_equiv (Equiv.addRight c) (f := fun t => sz (A *ᵥ raw w s L t))
    have fs : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin d → ℤ), (Function.support fun t => sz (A *ᵥ raw w s L (t + c))).Finite := fun A c =>
      ((fin A).preimage (Equiv.addRight c).injective.injOn).subset fun t h => h
    simp only [e1, sub_eq_add_neg]
    rw [finsum_add_distrib (fs _ _) (fs _ _), sh, sh, ← finsum_add_distrib (fin _) (fin _), ← ih]
    exact finsum_congr fun t => (parts (unit a) _ (raw w s L t)).2

/-- **4. The two rings feel the order, though the place does not tell it.** Yes along one axis and then yes along another is not the same, on the rings, as the other way about -/
theorem the_rings_feel_the_order : let w : Fin 3 → Fin 3 → ℝ := fun a => Pi.single a 1
    place w [(1, true), (0, true)] = place w [(0, true), (1, true)] ∧ weight w [(1, true), (0, true)] ≠ weight w [(0, true), (1, true)] := by
  intro w
  refine ⟨the_order_is_not_told w (List.Perm.swap _ _ _), fun e => ?_⟩
  have := congrFun (congrFun e 0) 1
  simp [weight, ans, w, along, Matrix.mul_apply, Fin.sum_univ_two] at this

/-! ## 2. On the page -/

/-- the places that are at most `N` hops from home along each axis -/
abbrev Box (d N : ℕ) : Type := {t : Fin d → ℤ // t ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) N}

theorem in_box {N : ℕ} {t : Fin d → ℤ} : (t ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) N) ↔ ∀ a, |t a| ≤ N := by simp [Fintype.mem_piFinset, abs_le]

/-- the three questions of two rings, one to an axis -/
def axes : Fin 3 → Fin 3 → ℝ := fun a => Pi.single a 1

theorem axes_unit : ∀ a, axes a ⬝ᵥ axes a = 1 := fun a => by simp [axes]

/-- twice the table of an answer, in whole numbers -/
def ansZ : Fin 3 × Bool → Matrix (Fin 2) (Fin 2) GaussianInt := fun h =>
  let e : GaussianInt := if h.2 then 1 else -1
  match h.1 with
  | 0 => !![1 + e, 0; 0, 1 - e]
  | 1 => !![1, e; e, 1]
  | 2 => !![1, -(e * ⟨0, 1⟩); e * ⟨0, 1⟩, 1]

theorem ansZ_is (h : Fin 3 × Bool) (i j : Fin 2) : ((ansZ h i j : GaussianInt) : ℂ) = 2 * ans axes h i j := by
  obtain ⟨a, s⟩ := h
  fin_cases a <;> cases s <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [ansZ, ans, axes, along, GaussianInt.toComplex_def'] <;> norm_num

variable {N n : ℕ} (at_ : Box 3 N × Fin 2 ≃ Fin n)

/-- a hop along axis `a`, as a table over the rings of the page -/
def hopTable (a : Fin 3) : Matrix (Fin n) (Fin n) GaussianInt := of fun r c =>
  if (at_.symm r).1.1 = (at_.symm c).1.1 + Pi.single a 1 then ansZ (a, true) (at_.symm r).2 (at_.symm c).2
  else if (at_.symm r).1.1 = (at_.symm c).1.1 - Pi.single a 1 then ansZ (a, false) (at_.symm r).2 (at_.symm c).2 else 0

/-- what is at the places, as a reading of the page's rings -/
def onRings (ψ : (Fin 3 → ℤ) → Fin 2 → ℂ) : Fin n → ℂ := fun r => ψ (at_.symm r).1.1 (at_.symm r).2

/-- the table does the hop, twice over, so long as it does not come to the edge of the page -/
theorem table_hops (a : Fin 3) (ψ : (Fin 3 → ℤ) → Fin 2 → ℂ) (inside : ∀ t, ψ t ≠ 0 → ∀ b, |t b| ≤ N) : ((hopTable at_ a).map GaussianInt.toComplex) *ᵥ onRings at_ ψ = onRings at_ (fun t => (2 : ℂ) • hopOn axes a ψ t) := by
  funext r
  obtain ⟨⟨⟨t, ht⟩, i⟩, rfl⟩ := at_.surjective r
  have ne : (Pi.single a (1 : ℤ) : Fin 3 → ℤ) a = 1 := Pi.single_eq_same _ _
  have pick : ∀ (u : Fin 3 → ℤ) (s : Bool), ∑ x : Box 3 N, (if x.1 = u then ∑ j, ((ansZ (a, s) i j : GaussianInt) : ℂ) * ψ x.1 j else 0) = 2 * (ans axes (a, s) *ᵥ ψ u) i := fun u s => by
    have val : ∑ j, ((ansZ (a, s) i j : GaussianInt) : ℂ) * ψ u j = 2 * (ans axes (a, s) *ᵥ ψ u) i := by
      rw [mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [ansZ_is]; ring
    by_cases m : u ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N
    · rw [Finset.sum_eq_single ⟨u, m⟩ (fun x _ hx => if_neg fun e => hx (Subtype.ext e)) (by simp), if_pos rfl]; exact val
    · have z : ψ u = 0 := by_contra fun c => m (in_box.2 (inside u c))
      rw [z, mulVec_zero, Pi.zero_apply, mul_zero]
      exact Finset.sum_eq_zero fun x _ => if_neg fun e : x.1 = u => m (by rw [← e]; exact x.2)
  rw [mulVec, dotProduct, ← at_.sum_comp, Fintype.sum_prod_type]
  simp only [onRings, Equiv.symm_apply_apply, hopTable, Matrix.map_apply, of_apply]
  have split : ∀ x : Box 3 N, (∑ j, ((if t = x.1 + Pi.single a 1 then ansZ (a, true) i j else if t = x.1 - Pi.single a 1 then ansZ (a, false) i j else 0 : GaussianInt) : ℂ) * ψ x.1 j) =
      (if x.1 = t - Pi.single a 1 then ∑ j, ((ansZ (a, true) i j : GaussianInt) : ℂ) * ψ x.1 j else 0) + if x.1 = t + Pi.single a 1 then ∑ j, ((ansZ (a, false) i j : GaussianInt) : ℂ) * ψ x.1 j else 0 := fun x => by
    by_cases h1 : x.1 = t - Pi.single a 1
    · have h2 : ¬ x.1 = t + Pi.single a 1 := fun e => by have := congrFun (h1.symm.trans e) a; simp at this; omega
      rw [if_pos h1, if_neg h2, add_zero]; refine Finset.sum_congr rfl fun j _ => ?_; rw [if_pos (by rw [h1]; abel)]
    · rw [if_neg h1, zero_add]
      by_cases h2 : x.1 = t + Pi.single a 1
      · rw [if_pos h2]; refine Finset.sum_congr rfl fun j _ => ?_; rw [if_neg fun e => h1 (by rw [e]; abel), if_pos (by rw [h2]; abel)]
      · rw [if_neg h2]; refine Finset.sum_eq_zero fun j _ => ?_; rw [if_neg fun e => h1 (by rw [e]; abel), if_neg fun e => h2 (by rw [e]; abel), map_zero, zero_mul]
  rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_add_distrib, pick, pick, hopOn]
  simp [mul_add]

variable {m : ℕ} {σ : Fin m → Equiv.Perm (Fin n)}

/-- **5. The hops are done by the page's own lines.** Rings stand two to a place. For each axis there are merged runs of lines that do the hop, four times over, on whatever does not come to the edge -/
theorem hops_on_the_page (h : Joined σ) (a : Fin 3) : ∃ S : List (List (Step n m)), ∀ (H : List (Bits n)) (c : ℂ) (ψ : (Fin 3 → ℤ) → Fin 2 → ℂ), (∀ t, ψ t ≠ 0 → ∀ b, |t b| ≤ N) → zs H = c • onRings at_ ψ → zs (done σ S H) = (4 * c) • onRings at_ (hopOn axes a ψ) := by
  obtain ⟨S, hS⟩ := Simple.twice h (hopTable at_ a)
  refine ⟨S, fun H c ψ ins e => ?_⟩
  rw [Simple.done_is, hS, e, Matrix.smul_mulVec, mulVec_smul, table_hops at_ a ψ ins]
  funext r; simp only [Pi.smul_apply, onRings, smul_eq_mul]; ring

/-- **6. So all the runs are done at once.** From a heap that stands at home, merged runs of lines leave, on the rings of each place, the sum over all the runs of hops that get there -/
theorem raw_on_the_page (h : Joined σ) (s : Fin 2 → GaussianInt) : ∃ H₀ : List (Bits n), (∀ r, (at_.symm r).1.1 ≠ 0 → zs H₀ r = 0) ∧ ∀ L : List (Fin 3), L.length ≤ N → ∃ S : List (List (List (Step n m))), S.length = L.length ∧
    zs (S.foldr (fun S H => done σ S H) H₀) = (2 * 4 ^ L.length : ℂ) • onRings at_ (raw axes (fun i => ((s i : GaussianInt) : ℂ)) L) := by
  obtain ⟨H₀, e₀⟩ := Simple.every_number fun r : Fin n => if (at_.symm r).1.1 = 0 then s (at_.symm r).2 else 0
  refine ⟨H₀, fun r hr => by rw [e₀]; simp [hr], fun L => ?_⟩
  induction L with
  | nil =>
    refine fun _ => ⟨[], rfl, ?_⟩
    rw [List.foldr_nil, e₀]; funext r; by_cases z : (at_.symm r).1.1 = 0 <;> simp [onRings, raw, z]
  | cons a L ih =>
    intro le
    rw [List.length_cons] at le
    obtain ⟨S, l, e⟩ := ih (by omega)
    obtain ⟨S1, h1⟩ := hops_on_the_page at_ h a
    refine ⟨S1 :: S, by rw [List.length_cons, l, List.length_cons], ?_⟩
    rw [List.foldr_cons, h1 _ _ _ (fun t ht b => (no_farther axes _ L t ht b).trans (by exact_mod_cast (by omega : L.length ≤ N))) e, List.length_cons, raw, pow_succ]
    congr 1; ring

/-! ## 3. One record, and it is at one place -/

variable {M : ℕ → ℕ} (τ : ∀ k, Fin (M k) → Equiv.Perm (Fin k))

/-- what the question "where is it?" leaves. Its answers are the places, and an answer's rings are the two that stand there -/
noncomputable abbrev Where (H : List (Bits n)) : Trial n := Trial.next τ ⟨Unit, inferInstance, fun _ => H⟩ (fun _ => Box 3 N) (fun _ r => (at_.symm r).1) fun _ => [[]]

/-- **the question "where is it?"** may be asked of any heap that does not cancel -/
noncomputable def whereIsIt (H : List (Bits n)) (live : self H ≠ 0) : Asked τ (Where at_ τ H) :=
  .next (.start H live) (fun _ => Box 3 N) (fun _ r => (at_.symm r).1) (fun _ => [[]]) 1 le_rfl fun _ => keeps_one τ

theorem left_at (H : List (Bits n)) (x : Box 3 N) : (self ((Where at_ τ H).left ⟨(), x⟩) : ℝ) = 2 * sz fun i => zs H (at_ (x, i)) := by
  classical
  rw [self_sum, ← at_.sum_comp, Fintype.sum_prod_type]
  have v : ∀ (y : Box 3 N) (i : Fin 2), zs ((Where at_ τ H).left ⟨(), x⟩) (at_ (y, i)) = if y = x then 2 * zs H (at_ (y, i)) else 0 := fun y i => by
    show zs (group (fun r => (at_.symm r).1) x (done (τ n) [[]] H)) (at_ (y, i)) = _
    rw [group_num, done_one]; simp
  rw [Finset.sum_eq_single x (fun y _ hy => Finset.sum_eq_zero fun i _ => by rw [v, if_neg hy, map_zero]) (by simp)]
  simp only [v, if_true, sz, map_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show normSq (2 : ℂ) = 4 by rw [normSq_apply]; norm_num]; ring

theorem over_unit {α : Type} [Fintype α] (f : (Σ _ : Unit, α) → ℝ) : ∑ p, f p = ∑ x, f ⟨(), x⟩ := by rw [Fintype.sum_sigma]; simp

/-- the share of a place: what stands on its two rings, out of all of it -/
theorem share_at (H : List (Bits n)) (x : Box 3 N) : shareOf (Where at_ τ H) ⟨(), x⟩ = (sz fun i => zs H (at_ (x, i))) / ∑ y : Box 3 N, sz fun i => zs H (at_ (y, i)) := by
  have e : ∑ j, (self ((Where at_ τ H).left j) : ℝ) = 2 * ∑ y : Box 3 N, sz fun i => zs H (at_ (y, i)) := by
    rw [Finset.mul_sum]; exact (over_unit _).trans (Finset.sum_congr rfl fun y _ => left_at at_ τ H y)
  show (self ((Where at_ τ H).left ⟨(), x⟩) : ℝ) / ∑ j, (self ((Where at_ τ H).left j) : ℝ) = _
  rw [e, left_at, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- just one place is recorded, for one ε, and it can't be undone -/
theorem just_one_place (H : List (Bits n)) (live : self H ≠ 0) (o : Order (Where at_ τ H)) {K k : ℕ} {θ : Fin k → Equiv.Perm (Fin (K + 1))} (μ : Meter θ (Where at_ τ H).ι) (P : Page K) (r : μ.Ready P) :
    (∃! x : Box 3 N, (μ.slot ⟨(), x⟩, false) ∈ (run θ (μ.tries o.tries) P).book) ∧ (run θ (μ.tries o.tries) P).book.card = P.book.card + 1 ∧ ¬ ∃ u, run θ u (run θ (μ.tries o.tries) P) = P := by
  obtain ⟨u, -, c, b, -⟩ := one_answer_comes τ (whereIsIt at_ τ H live) o μ P r
  obtain ⟨⟨⟨⟩, x⟩, hx, uq⟩ := u
  exact ⟨⟨x, hx, fun y hy => eq_of_heq (Sigma.mk.inj (uq ⟨(), y⟩ hy)).2⟩, c, b⟩

/-- **7. Raw, everywhere it can get to. Recorded, at one place.** Let the thing begin at home, its two rings as `s` with something there. Let it hop along any axes in turn, and record nothing on the way. Then ask where it is, with one meter for the trial and a slot for each place.
However the places left over come to the meter, just one place is recorded, at a cost of one ε, and it can't be undone. A place that all the runs together leave empty never comes. And each place has for its share the size of the sum over all the runs that get there, out of the size at home -/
theorem at_one_place (h : ∀ k, Joined (τ k)) (s : Fin 2 → GaussianInt) (s0 : sz (fun i => ((s i : GaussianInt) : ℂ)) ≠ 0) (L : List (Fin 3)) (le : L.length ≤ N) :
    ∃ (H : List (Bits n)) (live : self H ≠ 0),
      (∀ (o : Order (Where at_ τ H)) {K k : ℕ} {θ : Fin k → Equiv.Perm (Fin (K + 1))} (μ : Meter θ (Where at_ τ H).ι) (P : Page K), μ.Ready P →
        (∃! x : Box 3 N, (μ.slot ⟨(), x⟩, false) ∈ (run θ (μ.tries o.tries) P).book) ∧ (run θ (μ.tries o.tries) P).book.card = P.book.card + 1 ∧ ¬ ∃ u, run θ u (run θ (μ.tries o.tries) P) = P) ∧
      (∀ (o : Order (Where at_ τ H)) (x : Box 3 N), raw axes (fun i => ((s i : GaussianInt) : ℂ)) L x.1 = 0 → firstOf τ (whereIsIt at_ τ H live) o ≠ ⟨(), x⟩) ∧
      ∀ x : Box 3 N, shareOf (Where at_ τ H) ⟨(), x⟩ = sz (raw axes (fun i => ((s i : GaussianInt) : ℂ)) L x.1) / sz fun i => ((s i : GaussianInt) : ℂ) := by
  classical
  obtain ⟨H₀, -, all⟩ := raw_on_the_page at_ (h n) s
  obtain ⟨S, -, e⟩ := all L le
  generalize S.foldr (fun S H => done (τ n) S H) H₀ = H at e
  generalize hs : (fun i => ((s i : GaussianInt) : ℂ)) = v at s0 e ⊢
  have C0 : (0 : ℝ) < normSq (2 * 4 ^ L.length : ℂ) := normSq_pos.2 (mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num)))
  have at_x : ∀ x : Box 3 N, (sz fun i => zs H (at_ (x, i))) = normSq (2 * 4 ^ L.length : ℂ) * sz (raw axes v L x.1) := fun x => by
    rw [sz, sz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e, Pi.smul_apply, smul_eq_mul, normSq_mul (2 * 4 ^ L.length : ℂ), onRings, Equiv.symm_apply_apply]
  have total : ∑ x : Box 3 N, sz (raw axes v L x.1) = sz v := by
    rw [← nothing_is_lost axes axes_unit v L, finsum_eq_sum_of_support_subset (s := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N) _ fun t ht => Finset.mem_coe.2 (in_box.2 fun b =>
      (no_farther axes v L t (fun z => ht (by show sz (raw _ _ _ t) = 0; rw [z, sz_zero])) b).trans (by exact_mod_cast le))]
    exact Finset.sum_coe_sort (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) N) fun t => sz (raw axes v L t)
  have all' : ∑ y : Box 3 N, (sz fun i => zs H (at_ (y, i))) = normSq (2 * 4 ^ L.length : ℂ) * sz v := by
    rw [Finset.sum_congr rfl fun y _ => at_x y, ← Finset.mul_sum, total]
  have live : self H ≠ 0 := fun z => by
    have := self_sum H; rw [z, ← at_.sum_comp, Fintype.sum_prod_type] at this
    have q : ∑ x : Box 3 N, (sz fun i => zs H (at_ (x, i))) = 0 := by simp only [sz]; push_cast at this; linarith
    rw [all'] at q; exact (mul_ne_zero C0.ne' s0) q
  refine ⟨H, live, fun o K k θ μ P r => just_one_place at_ τ H live o μ P r, fun o x z => ?_, fun x => ?_⟩
  · refine what_leaves_nothing_never_comes τ (whereIsIt at_ τ H live) ⟨(), x⟩ ?_ o
    have := left_at at_ τ H x; rw [at_x, z, sz_zero, mul_zero, mul_zero] at this; exact_mod_cast this
  · rw [share_at, all', at_x, mul_div_mul_left _ _ C0.ne']

end Minimal
#print axioms Minimal.all_its_runs
#print axioms Minimal.no_farther
#print axioms Minimal.nothing_is_lost
#print axioms Minimal.the_rings_feel_the_order
#print axioms Minimal.hops_on_the_page
#print axioms Minimal.raw_on_the_page
#print axioms Minimal.at_one_place
