/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Settled
import Mathlib.Analysis.Matrix.Spectrum

/-!
**What can be asked of one occupant, however many strips it has.**
The question: three strips or more, where reading one output of each told more than quantum theory allows.
A question is put to a run. All that is said of it is how often each of its answers comes, as a number, for each run. These things are asked of the numbers:
* the order of the moments isn't told (a raw run);
* **jointness stops at pairs** (a reading, put in): what comes of three heaps of moments comes of them two at a time;
* **two moments that cancel leave nothing, and nothing tells how many there were**;
* **all of it is relational:** turn every strip alike, and nothing has changed;
* where nothing is, nothing is found, and no answer comes less often than never;
* it is found one way or another: what comes in all isn't changed by a step of one strip, or by the exchange of two.
Then the answers come as in quantum theory, for any number of strips and any run (`quantum_theorys_form`). So no way of asking tells more (`no_way_of_asking_does_better`). Two strips can be read at once (`two_at_once`). Three can't (`three_at_once_cannot_be_asked`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)

/-- where the occupant is at one of its moments: at which strip, and at which of its four places -/
abbrev Place (n : ℕ) : Type := Fin n × (Bool × Bool)
/-- the number that each strip comes to, over the run -/
noncomputable def comes {n : ℕ} (F : List (Place n)) : Fin n → ℂ := (F.map fun m => Pi.single m.1 (val m.2)).sum
/-- every strip one step on -/
def allOn {n : ℕ} (F : List (Place n)) : List (Place n) := F.map fun m => (m.1, turn m.2)
/-- one strip a step on, all through the run -/
def oneOn {n : ℕ} (s : Fin n) (F : List (Place n)) : List (Place n) := F.map fun m => if m.1 = s then (m.1, turn m.2) else m
/-- two strips exchanged, all through the run -/
def swapped {n : ℕ} (s t : Fin n) (F : List (Place n)) : List (Place n) := F.map fun m => (Equiv.swap s t m.1, m.2)

/-- **how often one answer comes,** for each run: all that is asked of it but the last -/
structure Count (n : ℕ) where
  /-- how often it comes -/
  often : List (Place n) → ℝ
  /-- the order isn't told -/
  order : ∀ F G : List (Place n), F.Perm G → often F = often G
  /-- jointness stops at pairs -/
  pairs : ∀ A B C : List (Place n), often (A ++ B ++ C) + often A + often B + often C = often (A ++ B) + often (A ++ C) + often (B ++ C) + often []
  /-- two that cancel leave nothing, and nothing tells how many there were -/
  cancel : ∀ (F : List (Place n)) (s : Fin n) (x : Bool × Bool), often (F ++ [(s, x), (s, turn (turn x))]) = often F
  /-- turn all alike and nothing has changed -/
  relational : ∀ F : List (Place n), often (allOn F) = often F
  /-- where nothing is, nothing is found -/
  nothing : often [] = 0

/-- **an answer:** it never comes less often than never -/
structure Answer (n : ℕ) extends Count n where
  least : ∀ F : List (Place n), 0 ≤ often F

/-- **a question** with the answers `O`. In all, it is found one way or another -/
structure Question (n : ℕ) (O : Type) [Fintype O] where
  answer : O → Answer n
  stepped : ∀ (s : Fin n) (F : List (Place n)), ∑ o, (answer o).often (oneOn s F) = ∑ o, (answer o).often F
  exchanged : ∀ (s t : Fin n) (F : List (Place n)), ∑ o, (answer o).often (swapped s t F) = ∑ o, (answer o).often F

variable {n : ℕ}

theorem comes_nil : comes ([] : List (Place n)) = 0 := rfl
theorem comes_cons (m : Place n) (F : List (Place n)) : comes (m :: F) = Pi.single m.1 (val m.2) + comes F := by simp [comes]
theorem comes_two (F G : List (Place n)) : comes (F ++ G) = comes F + comes G := by simp [comes]

namespace Count
variable (a : Count n)

/-- what two heaps have together, over what each has alone -/
def both (F G : List (Place n)) : ℝ := a.often (F ++ G) - a.often F - a.often G

theorem both_add (F G H : List (Place n)) : a.both F (G ++ H) = a.both F G + a.both F H := by
  have := a.pairs F G H; have z := a.nothing
  rw [List.append_assoc] at this; unfold both; linarith
theorem both_comm (F G : List (Place n)) : a.both F G = a.both G F := by
  unfold both; rw [a.order (F ++ G) (G ++ F) List.perm_append_comm]; ring
theorem both_nil (F : List (Place n)) : a.both F [] = 0 := by unfold both; rw [a.nothing]; simp
theorem both_turned (F G : List (Place n)) : a.both (allOn F) (allOn G) = a.both F G := by
  have e : allOn F ++ allOn G = allOn (F ++ G) := List.map_append.symm
  unfold both; rw [e, a.relational, a.relational, a.relational]

/-- the pair table: one moment with another -/
def pair (m m' : Place n) : ℝ := a.both [m] [m']
theorem pair_comm (m m' : Place n) : a.pair m m' = a.pair m' m := a.both_comm _ _
theorem pair_turned (s t : Fin n) (x y : Bool × Bool) : a.pair (s, turn x) (t, turn y) = a.pair (s, x) (t, y) := a.both_turned [(s, x)] [(t, y)]
theorem pair_opposite (m : Place n) (t : Fin n) (y : Bool × Bool) : a.pair m (t, turn (turn y)) = - a.pair m (t, y) := by
  have h := a.both_add [m] [(t, y)] [(t, turn (turn y))]
  have c := a.cancel [m] t y; have c0 := a.cancel [] t y
  have e : a.both [m] ([(t, y)] ++ [(t, turn (turn y))]) = 0 := by
    unfold both; simp only [List.nil_append, List.cons_append] at c c0 ⊢; rw [c, c0, a.nothing]; ring
  unfold pair; linarith
/-- alone, a moment counts half of itself with itself -/
theorem alone (s : Fin n) (x : Bool × Bool) : a.often [(s, x)] = a.pair (s, x) (s, x) / 2 := by
  have o := a.pair_opposite (s, x) s x
  have c := a.cancel [] s x
  have r : a.often [(s, turn (turn x))] = a.often [(s, x)] := by
    have := a.relational [(s, turn x)]; have h := a.relational [(s, x)]; simp only [allOn, List.map_cons, List.map_nil] at this h; rw [this, h]
  have u : a.pair (s, x) (s, turn (turn x)) = a.often [(s, x), (s, turn (turn x))] - a.often [(s, x)] - a.often [(s, turn (turn x))] := rfl
  simp only [List.nil_append] at c; rw [c, r, a.nothing] at u; linarith

/-- the matrix of an answer -/
noncomputable def table : Matrix (Fin n) (Fin n) ℂ := fun s t => ((a.pair (s, (true, true)) (t, (true, true)) : ℂ) - a.pair (s, (true, true)) (t, turn (true, true)) * I) / 4

theorem table_pair (s t : Fin n) (x y : Bool × Bool) : a.pair (s, x) (t, y) = 2 * (star (val x) * a.table s t * val y).re := by
  have h1 := a.pair_turned s t; have h2 := fun x y => a.pair_opposite (s, x) t y
  have p1 := h1 (true, true) (true, true); have p2 := h1 (false, true) (true, true); have p3 := h1 (false, false) (true, true)
  have q1 := h1 (true, true) (false, true); have q2 := h1 (false, true) (false, true); have q3 := h1 (false, false) (false, true)
  have r1 := h1 (true, true) (false, false); have r2 := h1 (false, true) (false, false); have r3 := h1 (false, false) (false, false)
  have s1 := h1 (true, true) (true, false); have s2 := h1 (false, true) (true, false); have s3 := h1 (false, false) (true, false)
  have t1 := h2 (true, true) (true, true); have t2 := h2 (true, true) (false, true)
  simp only [turn, Bool.not_true, Bool.not_false] at p1 p2 p3 q1 q2 q3 r1 r2 r3 s1 s2 s3 t1 t2
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> simp [table, turn, val] <;> linarith

theorem table_hermitian : a.table.IsHermitian := by
  ext s t
  have h := a.pair_comm (t, (true, true)) (s, (true, true))
  have k : a.pair (t, (true, true)) (s, turn (true, true)) = - a.pair (s, (true, true)) (t, turn (true, true)) := by
    have p := a.pair_opposite (s, turn (true, true)) t (true, true); have q := a.pair_turned s t (true, true) (turn (true, true)); rw [a.pair_comm]; linarith
  simp only [conjTranspose_apply, table, h, k]
  simp [Complex.ext_iff, Complex.div_re, Complex.div_im]

/-- the matrix read between two states -/
noncomputable def between (E : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) : ℝ := (star u ⬝ᵥ E *ᵥ v).re
theorem between_left (E : Matrix (Fin n) (Fin n) ℂ) (u v w : Fin n → ℂ) : between E (u + v) w = between E u w + between E v w := by simp [between, add_dotProduct]
theorem between_right (E : Matrix (Fin n) (Fin n) ℂ) (u v w : Fin n → ℂ) : between E u (v + w) = between E u v + between E u w := by simp [between, mulVec_add, dotProduct_add]
theorem between_single (E : Matrix (Fin n) (Fin n) ℂ) (s t : Fin n) (z w : ℂ) : between E (Pi.single s z) (Pi.single t w) = (star z * E s t * w).re := by
  rw [between, ← Pi.single_star, single_dotProduct, mulVec_single]; simp [mul_assoc]

theorem both_is (F G : List (Place n)) : a.both F G = 2 * between a.table (comes F) (comes G) := by
  have one : ∀ (m : Place n) (G : List (Place n)), a.both [m] G = 2 * between a.table (Pi.single m.1 (val m.2)) (comes G) := fun m G => by
    induction G with
    | nil => rw [a.both_nil, comes_nil]; simp [between]
    | cons k G ih => rw [show a.both [m] (k :: G) = a.both [m] [k] + a.both [m] G from a.both_add [m] [k] G, ih, comes_cons, between_right, between_single, show a.both [m] [k] = a.pair (m.1, m.2) (k.1, k.2) from rfl, a.table_pair]; ring
  induction F with
  | nil => rw [a.both_comm, a.both_nil, comes_nil]; simp [between]
  | cons m F ih => rw [a.both_comm, show a.both G (m :: F) = a.both G [m] + a.both G F from a.both_add G [m] F, a.both_comm G, a.both_comm G, one, ih, comes_cons, between_left]; ring

/-- **1. An answer comes as often as a matrix says, read on the numbers of the strips.** Nothing else of the run bears on it: not how many moments, nor their order -/
theorem often_is (F : List (Place n)) : a.often F = between a.table (comes F) (comes F) := by
  induction F with
  | nil => rw [a.nothing, comes_nil]; simp [between]
  | cons m F ih =>
    have h : a.both [m] F = a.often (m :: F) - a.often [m] - a.often F := rfl
    have k := a.both_is [m] F; have c := a.both_is F [m]; rw [a.both_comm] at c
    have e := a.alone m.1 m.2; have p := a.table_pair m.1 m.1 m.2 m.2
    have q : comes [m] = Pi.single m.1 (val m.2) := by simp [comes]
    rw [comes_cons, between_left, between_right, between_right, between_single]
    rw [q] at k c
    linarith [show a.often [m] = a.often [(m.1, m.2)] from rfl]

/-! ### every state is come near to by some run -/

theorem comes_turned (F : List (Place n)) : comes (allOn F) = I • comes F := by
  induction F with
  | nil => simp [allOn, comes]
  | cons m F ih =>
    rw [allOn, List.map_cons, ← allOn, comes_cons, ih, comes_cons, smul_add, ← Pi.single_smul]
    congr 2; rcases m with ⟨s, p, q⟩; cases p <;> cases q <;> simp [turn, val, Complex.ext_iff]

/-- the states that some run comes to -/
def reached (n : ℕ) : AddSubgroup (Fin n → ℂ) where
  carrier := {v | ∃ F : List (Place n), comes F = v}
  zero_mem' := ⟨[], rfl⟩
  add_mem' := by rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩; exact ⟨F ++ G, comes_two F G⟩
  neg_mem' := by rintro _ ⟨F, rfl⟩; exact ⟨allOn (allOn F), by rw [comes_turned, comes_turned, smul_smul, I_mul_I, neg_one_smul]⟩

theorem whole_numbers_are_reached (z w : Fin n → ℤ) : (fun s => 2 * ((z s : ℂ) + (w s : ℂ) * I)) ∈ reached n := by
  have r : ∀ s : Fin n, Pi.single s (2 : ℂ) ∈ reached n := fun s => ⟨[(s, (true, true)), (s, (true, false))], by
    rw [comes_cons, comes_cons, comes_nil, add_zero, ← Pi.single_add]; congr 1; simp [val, Complex.ext_iff]; norm_num⟩
  have i : ∀ s : Fin n, Pi.single s (2 * I : ℂ) ∈ reached n := fun s => by
    obtain ⟨F, h⟩ := r s
    exact ⟨allOn F, by rw [comes_turned, h, ← Pi.single_smul, smul_eq_mul, mul_comm]⟩
  have e : (fun s => 2 * ((z s : ℂ) + (w s : ℂ) * I)) = ∑ s, (z s • Pi.single s (2 : ℂ) + w s • Pi.single s (2 * I : ℂ) : Fin n → ℂ) := by
    funext t; simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    simp [Finset.sum_add_distrib]; ring
  rw [e]; exact sum_mem fun s _ => add_mem (zsmul_mem (r s) _) (zsmul_mem (i s) _)

theorem fractions_near : DenseRange (fun r : Fin n → ℚ × ℚ => fun s => ((r s).1 : ℂ) + ((r s).2 : ℂ) * I) := by
  have h : DenseRange (fun q : ℚ × ℚ => (q.1 : ℂ) + (q.2 : ℂ) * I) := by
    have h2 := (Complex.equivRealProdCLM.symm.surjective.denseRange).comp (Rat.denseRange_cast.prodMap Rat.denseRange_cast : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ))) Complex.equivRealProdCLM.symm.continuous
    convert h2 using 1; funext q; simp [Complex.equivRealProdCLM_symm_apply]
  exact DenseRange.piMap fun _ : Fin n => h

theorem between_scaled (E : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (v : Fin n → ℂ) : between E ((c : ℂ) • v) ((c : ℂ) • v) = c ^ 2 * between E v v := by
  simp only [between, mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring

end Count
open Count
namespace Answer
variable (a : Answer n)

/-- **2. No answer comes less often than never, of any state whatever** -/
theorem never_below (v : Fin n → ℂ) : 0 ≤ between a.table v v := by
  refine fractions_near.induction_on (p := fun v => 0 ≤ between a.table v v) v ?_ ?_
  · refine isClosed_le continuous_const ?_
    unfold between; refine Complex.continuous_re.comp ?_
    exact Continuous.dotProduct (continuous_star) (Continuous.matrix_mulVec continuous_const continuous_id)
  · intro r
    let D : ℕ := ∏ s, (r s).1.den * (r s).2.den
    have D0 : (D : ℝ) ≠ 0 := by exact_mod_cast Finset.prod_ne_zero_iff.2 fun s _ => mul_ne_zero (r s).1.den_nz (r s).2.den_nz
    have w : ∀ s, ∃ z w : ℤ, (D : ℂ) * (((r s).1 : ℂ) + ((r s).2 : ℂ) * I) = (z : ℂ) + (w : ℂ) * I := fun s => by
      obtain ⟨k, hk⟩ : (r s).1.den * (r s).2.den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ s)
      refine ⟨k * (r s).2.den * (r s).1.num, k * (r s).1.den * (r s).2.num, ?_⟩
      have e1 : ((r s).1 : ℂ) * (r s).1.den = (r s).1.num := by exact_mod_cast Rat.mul_den_eq_num _
      have e2 : ((r s).2 : ℂ) * (r s).2.den = (r s).2.num := by exact_mod_cast Rat.mul_den_eq_num _
      rw [hk]; push_cast; rw [← e1, ← e2]; ring
    choose z w h using w
    obtain ⟨F, hF⟩ := whole_numbers_are_reached z w
    have e : comes F = (((2 * D : ℝ)) : ℂ) • fun s => ((r s).1 : ℂ) + ((r s).2 : ℂ) * I := by
      rw [hF]; funext s; simp only [Pi.smul_apply, smul_eq_mul, ← h s]; push_cast; ring
    have l := a.least F
    rw [a.often_is, e, between_scaled] at l
    exact nonneg_of_mul_nonneg_right l (by positivity)

/-- so its matrix is a square, as every test of quantum theory is -/
theorem table_square : ∃ B : Matrix (Fin n) (Fin n) ℂ, a.table = Bᴴ * B := by
  let hA := a.table_hermitian
  let U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have e : ∀ i, 0 ≤ hA.eigenvalues i := fun i => by rw [hA.eigenvalues_eq]; exact a.never_below _
  refine ⟨diagonal (fun i => ((Real.sqrt (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ, ?_⟩
  have s : a.table = U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at this; exact this
  rw [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal, ← Matrix.mul_assoc]
  conv_lhs => rw [s]
  congr 3; funext i
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (e i)]

/-- how much there is of a state -/
noncomputable def much (v : Fin n → ℂ) : ℝ := ∑ s, normSq (v s)

theorem no_more_than_its_trace (v : Fin n → ℂ) : between a.table v v ≤ a.table.trace.re * much v := by
  obtain ⟨B, h⟩ := a.table_square
  have l : between a.table v v = ∑ i, ‖(B *ᵥ v) i‖ ^ 2 := by
    rw [between, h, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have t : a.table.trace.re = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    rw [h, Matrix.trace, Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [l, t, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have k : ‖(B *ᵥ v) i‖ ≤ ∑ j, ‖B i j‖ * ‖v j‖ := by
    rw [Matrix.mulVec, dotProduct]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_mul _ _).le)
  calc ‖(B *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖B i j‖ * ‖v j‖) ^ 2 := by gcongr
    _ ≤ (∑ j, ‖B i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp only [much, Complex.normSq_eq_norm_sq]

end Answer
open Answer

namespace Question
variable {O : Type} [Fintype O] (Q : Question n O)

/-- all the answers together -/
noncomputable def whole : Count n where
  often F := ∑ o, (Q.answer o).often F
  order F G h := Finset.sum_congr rfl fun o _ => (Q.answer o).order F G h
  pairs A B C := by simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => (Q.answer o).pairs A B C
  cancel F s x := Finset.sum_congr rfl fun o _ => (Q.answer o).cancel F s x
  relational F := Finset.sum_congr rfl fun o _ => (Q.answer o).relational F
  nothing := by simp [(Q.answer _).nothing]

theorem whole_table : Q.whole.table = ∑ o, (Q.answer o).table := by
  funext s t
  rw [Matrix.sum_apply]
  have h : ∀ m m' : Place n, (Q.whole.pair m m' : ℂ) = ∑ o, ((Q.answer o).pair m m' : ℂ) := fun m m' => by
    simp only [Count.pair, Count.both, whole, ← Finset.sum_sub_distrib]; push_cast; rfl
  simp only [Count.table, h, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_mul]

/-- **3. In all, it comes to the same whatever is asked:** so much for each strip, and nothing between two -/
theorem whole_is : ∃ c : ℝ, Q.whole.table = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have two : ∀ (f : Place n → Place n) (F G : List (Place n)), (∀ F, Q.whole.often (F.map f) = Q.whole.often F) → Q.whole.both (F.map f) (G.map f) = Q.whole.both F G := fun f F G h => by
    unfold Count.both; rw [← List.map_append, h, h, h]
  have off : ∀ s t : Fin n, s ≠ t → ∀ x y, Q.whole.pair (s, x) (t, y) = 0 := fun s t st x y => by
    have k : ∀ x, Q.whole.pair (s, turn x) (t, y) = Q.whole.pair (s, x) (t, y) := fun x => by
      have := two (fun m => if m.1 = s then (m.1, turn m.2) else m) [(s, x)] [(t, y)] (Q.stepped s)
      simpa [Count.pair, st.symm] using this
    have o := Q.whole.pair_opposite (t, y) s x
    rw [Q.whole.pair_comm, k, k, Q.whole.pair_comm (t, y)] at o; linarith
  have same : ∀ s t : Fin n, Q.whole.pair (s, (true, true)) (s, (true, true)) = Q.whole.pair (t, (true, true)) (t, (true, true)) := fun s t => by
    have := two (fun m => (Equiv.swap s t m.1, m.2)) [(s, (true, true))] [(s, (true, true))] (Q.exchanged s t)
    simpa [Count.pair] using this.symm
  have im : ∀ s : Fin n, Q.whole.pair (s, (true, true)) (s, turn (true, true)) = 0 := fun s => by
    have p := Q.whole.pair_opposite (s, turn (true, true)) s (true, true); have q := Q.whole.pair_turned s s (true, true) (turn (true, true))
    have r := Q.whole.pair_comm (s, turn (true, true)) (s, (true, true)); linarith
  rcases n with _ | n
  · exact ⟨0, by ext i; exact i.elim0⟩
  · refine ⟨Q.whole.pair (0, (true, true)) (0, (true, true)) / 4, ?_⟩
    ext s t
    by_cases st : s = t
    · subst st; simp [Count.table, im, same s 0]
    · simp [Count.table, off s t st, st]

/-- **Quantum theory's form.** Whatever is asked of one occupant, with whatever strips and whatever run: each answer has a matrix that is a square, together they are a number times one, and how often it comes is that matrix read on the numbers of the strips -/
theorem quantum_theorys_form : ∃ B : O → Matrix (Fin n) (Fin n) ℂ, (∃ c : ℝ, ∑ o, (B o)ᴴ * B o = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
    ∀ o F, (Q.answer o).often F = (star (comes F) ⬝ᵥ ((B o)ᴴ * B o) *ᵥ comes F).re := by
  choose B h using fun o => (Q.answer o).table_square
  refine ⟨B, ?_, fun o F => ?_⟩
  · obtain ⟨c, hc⟩ := Q.whole_is
    exact ⟨c, by rw [← hc, whole_table]; exact Finset.sum_congr rfl fun o _ => (h o).symm⟩
  · rw [(Q.answer o).often_is, h]; rfl

/-- **So no way of asking does better, for any number of strips.** Some runs are given, and one of them has been. A question is asked, as long as is liked, and each of its answers names one of the runs. Add up, over the runs, the share in which it is named rightly. With `n` strips that is at most `n` -/
theorem no_way_of_asking_does_better {D : Type} [Fintype D] [DecidableEq D] (run : D → List (Place n)) (guess : O → D) :
    ∑ d, (∑ o with guess o = d, (Q.answer o).often (run d)) / (∑ o, (Q.answer o).often (run d)) ≤ n := by
  obtain ⟨c, hc⟩ := Q.whole_is
  have all : ∀ F, ∑ o, (Q.answer o).often F = c * much (comes F) := fun F => by
    rw [show ∑ o, (Q.answer o).often F = Q.whole.often F from rfl, Q.whole.often_is, hc, between, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, dotProduct, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun s _ => ?_
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have tr : ∀ o, 0 ≤ (Q.answer o).table.trace.re := fun o => by
    rw [Matrix.trace, Complex.re_sum]; refine Finset.sum_nonneg fun s _ => ?_
    have := (Q.answer o).never_below (Pi.single s 1); rw [between_single] at this; simpa using this
  have t : ∑ o, (Q.answer o).table.trace.re = n * c := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← whole_table, hc]; simp [mul_comm]
  have m0 : ∀ v : Fin n → ℂ, 0 ≤ much v := fun v => Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _
  by_cases n0 : n = 0
  · subst n0; simp [all, much]
  by_cases c0 : c = 0
  · simp [all, c0]
  · have cp : 0 < c := by
      have : 0 ≤ (n : ℝ) * c := t ▸ Finset.sum_nonneg fun o _ => tr o
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right this (by exact_mod_cast Nat.pos_of_ne_zero n0)) (Ne.symm c0)
    calc _ ≤ ∑ d, (∑ o with guess o = d, (Q.answer o).table.trace.re) / c := Finset.sum_le_sum fun d _ => ?_
      _ = n := by rw [← Finset.sum_div, Finset.sum_fiberwise, t]; field_simp
    rw [all]
    rcases (m0 (comes (run d))).eq_or_lt with z | z
    · rw [← z]; simp; exact div_nonneg (Finset.sum_nonneg fun o _ => tr o) cp.le
    · rw [div_le_div_iff₀ (by positivity) cp]
      calc _ ≤ (∑ o with guess o = d, (Q.answer o).table.trace.re * much (comes (run d))) * c := by
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun o _ => ?_) cp.le
            rw [(Q.answer o).often_is]; exact (Q.answer o).no_more_than_its_trace _
        _ = _ := by rw [← Finset.sum_mul]; ring

/-- the same as a chance of being right, when each of the runs is as likely -/
theorem right_at_most {D : Type} [Fintype D] [DecidableEq D] (run : D → List (Place n)) (guess : O → D) :
    (∑ d, (∑ o with guess o = d, (Q.answer o).often (run d)) / (∑ o, (Q.answer o).often (run d))) / Fintype.card D ≤ n / Fintype.card D :=
  div_le_div_of_nonneg_right (Q.no_way_of_asking_does_better run guess) (Nat.cast_nonneg _)

end Question

/-! ## Two strips can be read at once, and three can't -/

/-- one output of a strip and one of another, each found marked or not -/
def readsTwo (i j : Bool) (v : Bool × Bool) (x y : Bool × Bool) : ℕ := (Finset.univ.filter fun g : Fin 4 => shown i (turn^[g.val] x) = v.1 ∧ shown j (turn^[g.val] y) = v.2).card
/-- one output of each of three strips -/
def readsThree (i j k : Bool) (v : Bool × Bool × Bool) (x y z : Bool × Bool) : ℕ :=
  (Finset.univ.filter fun g : Fin 4 => shown i (turn^[g.val] x) = v.1 ∧ shown j (turn^[g.val] y) = v.2.1 ∧ shown k (turn^[g.val] z) = v.2.2).card

theorem comes_perm {F G : List (Place n)} (h : F.Perm G) : comes F = comes G := (h.map _).sum_eq
theorem comes_cancels (F : List (Place n)) (s : Fin n) (x : Bool × Bool) : comes (F ++ [(s, x), (s, turn (turn x))]) = comes F := by
  rw [comes_two, comes_cons, comes_cons, comes_nil, add_zero, ← Pi.single_add, show val x + val (turn (turn x)) = 0 by rcases x with ⟨p, q⟩; cases p <;> cases q <;> simp [turn, val] <;> ring]; simp
theorem comes_oneOn (s : Fin n) (F : List (Place n)) (t : Fin n) : comes (oneOn s F) t = if t = s then I * comes F t else comes F t := by
  induction F with
  | nil => simp [oneOn, comes]
  | cons m F ih =>
    have e : oneOn s (m :: F) = (if m.1 = s then (m.1, turn m.2) else m) :: oneOn s F := rfl
    have w : ∀ x, val (turn x) = I * val x := fun x => by rcases x with ⟨p, q⟩; cases p <;> cases q <;> simp [turn, val, Complex.ext_iff]
    rw [e, comes_cons, comes_cons, Pi.add_apply, Pi.add_apply, ih]
    by_cases h : t = s <;> by_cases k : m.1 = s <;> simp [h, k, Pi.single_apply, w, mul_add] <;> try (intro q; exact absurd (q.symm.trans k) h)
theorem comes_swapped (s t : Fin n) (F : List (Place n)) (r : Fin n) : comes (swapped s t F) r = comes F (Equiv.swap s t r) := by
  induction F with
  | nil => simp [swapped, comes]
  | cons m F ih =>
    have e : swapped s t (m :: F) = (Equiv.swap s t m.1, m.2) :: swapped s t F := rfl
    rw [e, comes_cons, comes_cons, Pi.add_apply, Pi.add_apply, ih, Pi.single_apply, Pi.single_apply]
    congr 2; exact propext ⟨fun q => by rw [q, Equiv.swap_apply_self], fun q => by rw [← q, Equiv.swap_apply_self]⟩

/-- the answer that looks along one row of numbers -/
noncomputable def along (w : Fin n → ℂ) : Answer n where
  often F := normSq (w ⬝ᵥ comes F)
  order F G h := by rw [comes_perm h]
  pairs A B C := by simp only [comes_two, comes_nil, dotProduct_add, dotProduct_zero, normSq_apply, add_re, add_im, zero_re, zero_im]; ring
  cancel F s x := by rw [comes_cancels]
  relational F := by rw [comes_turned, dotProduct_smul, smul_eq_mul, normSq_mul, normSq_I, one_mul]
  nothing := by simp [comes_nil]
  least F := normSq_nonneg _

/-- how an output looks at a strip -/
noncomputable def look (i v : Bool) : ℂ := (if v then 1 else -1) * (if i then 1 else -I)

/-- **Two strips can be read at once.** One output of each, at one moment: that is a question like any other, and this is why one occupant never told too much -/
noncomputable def bothRead (i j : Bool) : Question 2 (Bool × Bool) where
  answer v := along ![look i v.1, look j v.2]
  stepped s F := by
    simp only [along, dotProduct, Fin.sum_univ_two, comes_oneOn, Fintype.sum_prod_type, Fintype.sum_bool, cons_val_zero, cons_val_one]
    fin_cases s <;> cases i <;> cases j <;> simp [look, normSq_apply] <;> ring
  exchanged s t F := by
    simp only [along, dotProduct, Fin.sum_univ_two, comes_swapped, Fintype.sum_prod_type, Fintype.sum_bool, cons_val_zero, cons_val_one]
    fin_cases s <;> fin_cases t <;> cases i <;> cases j <;> simp [look, normSq_apply] <;> ring

/-- the two parts of a strip's number as an output sees it, in whole numbers -/
def part (i v : Bool) (x : Bool × Bool) : ℤ × ℤ :=
  let u : Bool → ℤ := fun b => if b then 1 else -1
  (u v * (if i then u x.1 else u x.2), u v * (if i then u x.2 else - u x.1))
theorem part_is (i v : Bool) (x : Bool × Bool) : look i v * val x = ((part i v x).1 : ℂ) + ((part i v x).2 : ℂ) * I := by
  rcases x with ⟨p, q⟩; cases i <;> cases v <;> cases p <;> cases q <;> simp [look, val, part, Complex.ext_iff]
theorem counted (i j : Bool) (v x y : Bool × Bool) : (4 * readsTwo i j v x y : ℤ) = ((part i v.1 x).1 + (part j v.2 y).1) ^ 2 + ((part i v.1 x).2 + (part j v.2 y).2) ^ 2 := by revert i j v x y; decide

/-- two strips are asked at once, each for one of its outputs: for one moment at each strip, the rate of a pair of answers is four times the count `readsTwo` -/
theorem two_at_once (i j : Bool) (v : Bool × Bool) (x y : Bool × Bool) : ((bothRead i j).answer v).often [(0, x), (1, y)] = 4 * readsTwo i j v x y := by
  have e : ![look i v.1, look j v.2] ⬝ᵥ comes [((0 : Fin 2), x), (1, y)] = look i v.1 * val x + look j v.2 * val y := by simp [dotProduct, Fin.sum_univ_two, comes]
  have c : (4 * readsTwo i j v x y : ℝ) = ((4 * readsTwo i j v x y : ℤ) : ℝ) := by push_cast; ring
  show normSq (![look i v.1, look j v.2] ⬝ᵥ comes [((0 : Fin 2), x), (1, y)]) = _
  rw [e, part_is, part_is, c, counted, normSq_apply]; push_cast; simp; ring

/-- **Three can't.** Say that some answer comes, for an occupant that has had one moment at each of three strips, just as often as one output of each is found so and so. Then for an occupant that has been at only two of them it comes less often than never -/
theorem three_at_once (a : Count 3) (i j k : Bool) (v : Bool × Bool × Bool) (c : ℝ) (hc : 0 < c)
    (h : ∀ x y z, a.often [(0, x), (1, y), (2, z)] = c * readsThree i j k v x y z) : ∃ s t : Fin 3, s ≠ t ∧ ∃ x y, a.often [(s, x), (t, y)] < 0 := by
  have b : ∀ i v : Bool, ∃ x : Bool × Bool, ∀ g : Fin 4, (shown i (turn^[g.val] x) = v ↔ g.val < 2) ∧ (shown i (turn^[g.val] (turn (turn x))) = v ↔ ¬ g.val < 2) := by decide
  obtain ⟨x, hx⟩ := b i v.1; obtain ⟨y, hy⟩ := b j v.2.1; obtain ⟨z, hz⟩ := b k v.2.2
  have three : ∀ x y z, a.often [(0, x), (1, y), (2, z)] = a.often [(0, x)] + a.often [(1, y)] + a.often [(2, z)] + a.pair (0, x) (1, y) + a.pair (0, x) (2, z) + a.pair (1, y) (2, z) := fun x y z => by
    have p := a.pairs [(0, x)] [(1, y)] [(2, z)]; rw [a.nothing] at p; unfold Count.pair Count.both; simp only [List.cons_append, List.nil_append] at p ⊢; linarith
  have n1 : a.often [(0, x), (1, y), (2, z)] = c * 2 := by rw [h]; congr 1; norm_cast; simp only [readsThree, hx, hy, hz]; decide
  have n2 : a.often [(0, x), (1, y), (2, turn (turn z))] = 0 := by rw [h]; simp only [readsThree, hx, hy, hz]; simp
  have n3 : a.often [(0, x), (1, turn (turn y)), (2, z)] = 0 := by rw [h]; simp only [readsThree, hx, hy, hz]; simp
  have n4 : a.often [(0, x), (1, turn (turn y)), (2, turn (turn z))] = 0 := by rw [h]; simp only [readsThree, hx, hy, hz]; simp
  have r : ∀ (s : Fin 3) x, a.often [(s, turn (turn x))] = a.often [(s, x)] := fun s x => by
    have p := a.relational [(s, turn x)]; have q := a.relational [(s, x)]; simp only [allOn, List.map_cons, List.map_nil] at p q; rw [p, q]
  have two : ∀ m m' : Place 3, a.often [m, m'] = a.often [m] + a.often [m'] + a.pair m m' := fun m m' => by unfold Count.pair Count.both; simp
  have o : ∀ m t y, a.pair m (t, turn (turn y)) = - a.pair m (t, y) := a.pair_opposite
  have o' : ∀ s y m, a.pair (s, turn (turn y)) m = - a.pair (s, y) m := fun s y m => by rw [a.pair_comm, o, a.pair_comm]
  rw [three] at n1 n2 n3 n4; simp only [r, o, o', neg_neg] at n2 n3 n4
  by_contra q; push Not at q
  have q1 := q 0 1 (by decide) x (turn (turn y)); have q2 := q 0 2 (by decide) x (turn (turn z)); have q3 := q 1 2 (by decide) y (turn (turn z))
  rw [two, r, o] at q1 q2 q3
  linarith

/-- so there is no such question -/
theorem three_at_once_cannot_be_asked (a : Answer 3) (i j k : Bool) (v : Bool × Bool × Bool) (c : ℝ) (hc : 0 < c) : ¬ ∀ x y z, a.often [(0, x), (1, y), (2, z)] = c * readsThree i j k v x y z := fun h => by
  obtain ⟨s, t, -, x, y, l⟩ := three_at_once a.toCount i j k v c hc h
  exact absurd (a.least _) (not_le.2 l)

/-- **One meeting with each of two strips told how many moments there were.** Put two that cancel into the first strip's past. The count of like cases goes up by four for each moment of the other. That is what made it too sharp for a long run -/
theorem it_told_how_many (i : Bool) (X Y : List (Bool × Bool)) (x : Bool × Bool) : alikeIn i i (X ++ [x, turn (turn x)]) Y = alikeIn i i X Y + 4 * Y.length := by
  have p := (one_meeting_each (X ++ [x, turn (turn x)]) Y).1 i; have q := (one_meeting_each X Y).1 i
  have e : number (X ++ [x, turn (turn x)]) = number X := by
    have : ∀ x, val x + val (turn (turn x)) = 0 := by rintro ⟨p, q⟩; cases p <;> cases q <;> simp [turn, val] <;> ring
    simp [number, this x]
  rw [e] at p; have l : ((X ++ [x, turn (turn x)]).length : ℝ) = X.length + 2 := by simp
  rw [l] at p
  have : (alikeIn i i (X ++ [x, turn (turn x)]) Y : ℝ) = (alikeIn i i X Y + 4 * Y.length : ℕ) := by push_cast; linarith
  exact_mod_cast this

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.Count.often_is
#print axioms Minimal.Stages.Own.Question.quantum_theorys_form
#print axioms Minimal.Stages.Own.Question.no_way_of_asking_does_better
#print axioms Minimal.Stages.Own.Question.right_at_most
#print axioms Minimal.Stages.Own.two_at_once
#print axioms Minimal.Stages.Own.three_at_once
#print axioms Minimal.Stages.Own.three_at_once_cannot_be_asked
#print axioms Minimal.Stages.Own.it_told_how_many
