/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalForms
import MinimalFarEnd
import MinimalClauses5
import GridOfAnswers

/-!
**The other fourteen of the twenty results, on the minimal page.**

The chain proves twenty results of its drawing. The six main ones are K1 to K5 and the closing theorem. These have the chain's numbers, 1 to 14. Most are earlier forms of K1 to K5 and the closing theorem, which is why they stand here by themselves and not in the main theorem.
A family's number is the chain's times one fixed number, which no question sees.
-/

set_option autoImplicit false

open Matrix hiding vec
open Complex Filter Topology
open scoped ComplexOrder

namespace Minimal.Stages

open Simple (Bits turn Step step steps val done self size_nonneg size_zero cut cut_near root)

variable [Movers] {k m n : ℕ}

/-! ## 1 to 3. One drawing, one number, one form -/

/-- a family's drawing: at each ring, how often each place stands there -/
def drawing (F : Fam n) (v : Fin n × Place) : ℕ := F.countP fun x => x v.1 == v.2
/-- a family's number, off its drawing: each place's number, as often as it stands there -/
noncomputable def numberBy (F : Fam n) : Fin n → ℂ := fun r => ∑ p : Place, (drawing F (r, p) : ℂ) * val p

omit [Movers] in
/-- **2. A family's number, off its drawing, is its members' sum** -/
theorem r02_a_familys_number_is_its_members_sum (F : Fam n) (r : Fin n) : numberBy F r = (F.map fun x => val (x r)).sum ∧ numberBy F r = num F r := by
  have a : numberBy F r = (F.map fun x => val (x r)).sum := by
    induction F with
    | nil => simp [numberBy, drawing]
    | cons x F ih =>
      rw [List.map_cons, List.sum_cons, ← ih, numberBy, numberBy, ← Finset.sum_erase_add _ _ (Finset.mem_univ (x r)), ← Finset.sum_erase_add (Finset.univ : Finset Place) (fun p => (drawing F (r, p) : ℂ) * val p) (Finset.mem_univ (x r))]
      have e : ∀ p : Place, drawing (x :: F) (r, p) = drawing F (r, p) + if x r == p then 1 else 0 := fun p => by rw [drawing, List.countP_cons]; rfl
      rw [e, Finset.sum_congr rfl fun p hp => by rw [e, if_neg (by simpa using (Finset.ne_of_mem_erase hp).symm), add_zero]]
      simp; ring
  refine ⟨a, a.trans ?_⟩
  clear a
  induction F with
  | nil => simp [num]
  | cons x F ih => rw [List.map_cons, List.sum_cons, ih]; simp [num, vec]

/-- **3. One number, one form.** And families of one form have every reading of the one number alike -/
theorem r03_one_number_one_form (F F' : Fam n) : (numberBy F = numberBy F' → OneForm F F') ∧
    (OneForm F F' → ∀ A : Matrix (Fin n) (Fin n) GaussianInt, Aᴴ = A → form (num F) (num F) (A.map GaussianInt.toComplex) = form (num F') (num F') (A.map GaussianInt.toComplex)) := by
  have e : ∀ F : Fam n, numberBy F = num F := fun F => funext fun r => (r02_a_familys_number_is_its_members_sum F r).2
  refine ⟨fun h => (one_form_is_one_turn F F').2 ⟨1, by simp, by rw [one_smul, ← e, ← e, h]⟩, fun h A _ => ?_⟩
  obtain ⟨u, hu, hn⟩ := (one_form_is_one_turn F F').1 h
  have uu : star u * u = 1 := by rw [star_def, mul_comm, mul_conj, normSq_eq_norm_sq, hu]; simp
  rw [form, form, hn, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, uu, one_smul]

/-- **1. One drawing, one form** -/
theorem r01_one_drawing_one_form (F F' : Fam n) (h : drawing F = drawing F') : OneForm F F' :=
  (r03_one_number_one_form F F').1 (funext fun r => by simp only [numberBy, h])

/-! ## 4. The places are the grid -/

variable {d : ℕ}

/-- one form is an equivalence, so places can be told by it -/
theorem one_form_is_an_equivalence : Equivalence (OneForm (n := n)) where
  refl F := (one_form_iff F F).2 fun _ _ _ _ => rfl
  symm h := (one_form_iff _ _).2 fun A S L c => ((one_form_iff _ _).1 h A S L c).symm
  trans h h' := (one_form_iff _ _).2 fun A S L c => ((one_form_iff _ _).1 h A S L c).trans ((one_form_iff _ _).1 h' A S L c)

/-- the place a run of hops reaches: the marks it leaves, and all that is one form with them. A hop leaves a mark on its own axis' ring, and one ring is touched by no hop -/
def placeOf (w : Minimal.Run d) : Quot (OneForm (n := d + 1)) := Quot.mk _ (Minimal.marks w)

theorem same_place (w w' : Minimal.Run d) : placeOf w = placeOf w' ↔ Minimal.tally w = Minimal.tally w' := by
  rw [placeOf, placeOf]
  refine ⟨fun h => ?_, fun h => Quot.sound ((one_form_is_one_turn _ _).2 ⟨1, by simp, ?_⟩)⟩
  · obtain ⟨u, -, e⟩ := (one_form_is_one_turn _ _).1 (one_form_is_an_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h))
    rw [num_is, num_is] at e
    have two : (2 * (1 + I) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero one_add_I
    have h0 := congrFun e 0
    rw [Pi.smul_apply, (Minimal.marks_num w').1, (Minimal.marks_num w).1, smul_eq_mul] at h0
    have u1 : u = 1 := (mul_right_cancel₀ two (by rw [one_mul]; exact h0)).symm
    funext a
    have ha := congrFun e a.succ
    rw [Pi.smul_apply, (Minimal.marks_num w').2, (Minimal.marks_num w).2, u1, one_smul] at ha
    exact_mod_cast (mul_left_cancel₀ two ha).symm
  · rw [one_smul, num_is, num_is]
    funext p; refine Fin.cases ?_ (fun a => ?_) p
    · rw [(Minimal.marks_num w).1, (Minimal.marks_num w').1]
    · rw [(Minimal.marks_num w).2, (Minimal.marks_num w').2, h]

/-- **4. The places are the grid,** the older one: whatever runs of hops can be made, if a run less its last hop can be made, and none at all can -/
theorem r04_the_places_are_the_grid (Made : Minimal.Run d → Prop) (h0 : Made []) (ht : ∀ h w, Made (h :: w) → Made w) :
    (∀ h (w w' : Minimal.Run d), placeOf w = placeOf w' → placeOf (h :: w) = placeOf (h :: w')) ∧
    ∃ E : {p : Quot (OneForm (n := d + 1)) // ∃ w, Made w ∧ placeOf w = p} → (Fin d → ℤ), Function.Injective E ∧ E ⟨placeOf [], [], h0, rfl⟩ = 0 ∧
      (∀ w (hw : Made w), E ⟨placeOf w, w, hw, rfl⟩ = Minimal.tally w) ∧
      (∀ (h : Fin d × Bool) w (hw : Made (h :: w)), E ⟨placeOf (h :: w), h :: w, hw, rfl⟩ = (if h.2 = true then Pi.single h.1 1 else -Pi.single h.1 1) + E ⟨placeOf w, w, ht h w hw, rfl⟩) ∧
      ∀ v, (∃ p, E p = v) ↔ ∃ w, Made w ∧ Minimal.tally w = v := by
  refine ⟨fun h w w' e => (same_place _ _).2 (by obtain ⟨a, s⟩ := h; rw [Minimal.tally, Minimal.tally, (same_place w w').1 e]), ?_⟩
  let E : {p : Quot (OneForm (n := d + 1)) // ∃ w, Made w ∧ placeOf w = p} → (Fin d → ℤ) := fun p => Minimal.tally p.2.choose
  have at_ : ∀ w (hw : Made w), E ⟨placeOf w, w, hw, rfl⟩ = Minimal.tally w := fun w hw => (same_place _ _).1 (Exists.choose_spec (⟨w, hw, rfl⟩ : ∃ w', Made w' ∧ placeOf w' = placeOf w)).2
  refine ⟨E, ?_, at_ [] h0, at_, fun h w hw => ?_, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨_, w, hw, rfl⟩ ⟨_, w', hw', rfl⟩ e
    rw [at_ w hw, at_ w' hw'] at e
    exact Subtype.ext ((same_place _ _).2 e)
  · rw [at_ _ hw, at_ _ (ht h w hw)]; obtain ⟨a, s⟩ := h; rfl
  · rintro ⟨⟨_, w, hw, rfl⟩, e⟩; exact ⟨w, hw, by rw [← at_ w hw, e]⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨_, at_ w hw⟩

/-! ## 5. The field's end -/

/-- **5. The field's end.** A family at each point. Each ring that is read turned once, at every point, turns its number by a quarter, and no question sees it -/
theorem r05_the_fields_end {Pt : Type*} (F : Pt → Fam n) : (∀ p, num (after [knock n] (F p)) = I • num (F p)) ∧ ∀ p L (S : Merged n), oneShare L S (after [knock n] (F p)) = oneShare L S (F p) := by
  have a : ∀ F : Fam n, num (after [knock n] F) = I • num F := fun F => by rw [num_after, mat_single, mat1_knock, smul_mulVec, one_mulVec]
  refine ⟨fun p => a _, fun p L S => ?_⟩
  have e := fun S => (one_turn_unseen (F p) (after [knock n] (F p))).2 ⟨I, by simp, a _⟩ S
  rw [oneShare, oneShare, e, e]

/-! ## 6. The circle's end -/

/-- to pass a link, that is some rings at rest: for each of them two runs merged, one for each output -/
def throughLink (l : List Place) : Merged 1 := l.flatMap fun p => [List.replicate (if p.1 then 0 else 2) (.inl 0), List.replicate (if p.2 then 1 else 3) (.inl 0)]
/-- the link's number -/
def linkZ (l : List Place) : GaussianInt := (l.map fun p => (⟨if p.1 then 1 else -1, if p.2 then 1 else -1⟩ : GaussianInt)).sum
/-- the number of a run through links, one after another. A link taken the other way does as `σ` says -/
def alongZ (σ : GaussianInt →+* GaussianInt) (w : List (List Place × Bool)) : GaussianInt := (w.map fun h => if h.2 then linkZ h.1 else σ (linkZ h.1)).prod
open Classical in
/-- the turn of a number: the number against its mirror -/
noncomputable def against (z : ℂ) : Circle := if h : z = 0 then 1 else ⟨z / star z, mem_sphere_zero_iff_norm.mpr (by rw [norm_div, star_def, norm_conj, div_self (norm_ne_zero_iff.mpr h)])⟩

omit [Movers] in
theorem against_is (z : ℂ) (hz : z ≠ 0) : ((against z : Circle) : ℂ) = z / star z := by
  rw [show against z = ⟨z / star z, mem_sphere_zero_iff_norm.mpr (by rw [norm_div, star_def, norm_conj, div_self (norm_ne_zero_iff.mpr hz)])⟩ from dif_neg hz]

theorem mat1_turns (r : Fin n) (j : ℕ) : mat1 (List.replicate j (.inl r) : Run n) = turnOne r (I ^ j) := by
  have two : ∀ a b : ℂ, turnOne r a * turnOne r b = turnOne r (a * b) := fun a b => by
    rw [turnOne, turnOne, diagonal_mul_diagonal, turnOne]; congr 1; funext c; by_cases h : c = r <;> simp [h]
  induction j with
  | zero => simp [mat1_nil, turnOne]
  | succ j ih =>
    rw [List.replicate_succ, ← List.singleton_append, mat1_append, ih, show mat1 ([.inl r] : Run n) = turnOne r I from ?_, two, pow_succ]
    simp only [mat1, List.map_cons, List.map_nil, List.reverse_singleton, List.prod_singleton, line, Simple.M1, turnOne]
    congr 1; funext c; by_cases h : c = r <;> simp [h]

theorem linkZ_every (z : GaussianInt) : ∃ l : List Place, linkZ l = 2 * z := by
  have app : ∀ l l' : List Place, linkZ (l ++ l') = linkZ l + linkZ l' := fun l l' => by simp [linkZ]
  have rep : ∀ (l : List Place) (j : ℕ), linkZ (List.replicate j l).flatten = (j : GaussianInt) * linkZ l := fun l j => by
    induction j with
    | zero => simp [linkZ]
    | succ j ih => rw [List.replicate_succ, List.flatten_cons, app, ih]; push_cast; ring
  let r1 : List Place := [(true, true), (true, false)]; let r2 : List Place := [(false, true), (false, false)]
  let i1 : List Place := [(true, true), (false, true)]; let i2 : List Place := [(true, false), (false, false)]
  refine ⟨(List.replicate z.re.toNat r1).flatten ++ (List.replicate (-z.re).toNat r2).flatten ++ ((List.replicate z.im.toNat i1).flatten ++ (List.replicate (-z.im).toNat i2).flatten), ?_⟩
  rw [app, app, app, rep, rep, rep, rep]
  have a : linkZ r1 = ⟨2, 0⟩ := rfl
  have b : linkZ r2 = ⟨-2, 0⟩ := rfl
  have c : linkZ i1 = ⟨0, 2⟩ := rfl
  have e : linkZ i2 = ⟨0, -2⟩ := rfl
  rw [a, b, c, e]
  have h1 : (z.re.toNat : ℤ) - (-z.re).toNat = z.re := by omega
  have h2 : (z.im.toNat : ℤ) - (-z.im).toNat = z.im := by omega
  apply Zsqrtd.ext <;> simp <;> omega

/-- **6. The circle's end.** To pass a link multiplies the number of what passes by the link's number. And the turns so made, by runs through links, fill the circle to any fineness -/
theorem r06_the_circles_end : (∀ (l : List Place) (F : Fam 1), num (after (throughLink l) F) = (linkZ l : ℂ) • num F) ∧
    ∀ σ : GaussianInt →+* GaussianInt, DenseRange fun w : List (List Place × Bool) => against (alongZ σ w : ℂ) := by
  constructor
  · intro l F
    have : mat (throughLink l) = (linkZ l : ℂ) • 1 := by
      induction l with
      | nil => simp [throughLink, linkZ, mat]
      | cons p l ih =>
        rw [show throughLink (p :: l) = [List.replicate (if p.1 then 0 else 2) (.inl 0), List.replicate (if p.2 then 1 else 3) (.inl 0)] ++ throughLink l from rfl, mat_append, ih, mat_cons, mat_single, mat1_turns, mat1_turns,
          show linkZ (p :: l) = (⟨if p.1 then 1 else -1, if p.2 then 1 else -1⟩ : GaussianInt) + linkZ l by simp [linkZ]]
        have i3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
        ext a b; fin_cases a; fin_cases b
        rcases p with ⟨p, q⟩; cases p <;> cases q <;> simp [turnOne, GaussianInt.toComplex_def, i3] <;> ring
    rw [num_after, this, smul_mulVec, one_mulVec]
  · intro σ c
    -- half way round to it, met by numbers of links
    let u : ℂ := exp ((c : ℂ).arg / 2 * I)
    have u1 : ‖u‖ = 1 := by have := norm_exp_ofReal_mul_I ((c : ℂ).arg / 2); push_cast at this; exact this
    have u0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [u1]; exact one_ne_zero)
    have su : star u = u⁻¹ := by rw [star_def, ← Complex.inv_eq_conj u1]
    have uc : u / star u = c := by
      rw [su, div_inv_eq_mul, ← exp_add, ← add_mul, add_halves]
      have := norm_mul_exp_arg_mul_I (c : ℂ); rw [Circle.norm_coe] at this; simpa using this
    have lim := cut_near u
    rw [mem_closure_iff_seq_limit]
    choose l hl using fun D : ℕ => linkZ_every (cut D u)
    refine ⟨fun D => against (alongZ σ [(l D, true)] : ℂ), fun D => ⟨_, rfl⟩, ?_⟩
    refine tendsto_subtype_rng.mpr ?_
    have t : Tendsto (fun D : ℕ => ((cut D u : ℂ) / D) / star ((cut D u : ℂ) / D)) atTop (𝓝 (c : ℂ)) := by
      rw [← uc]; exact lim.div ((continuous_star.tendsto u).comp lim) (star_ne_zero.mpr u0)
    refine t.congr' ?_
    filter_upwards [lim.eventually_ne u0, eventually_gt_atTop 0] with D h1 h2
    have D0 : (D : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    have g0 : (cut D u : ℂ) ≠ 0 := fun h => h1 (by rw [h, zero_div])
    have e : (alongZ σ [(l D, true)] : ℂ) = 2 * (cut D u : ℂ) := by simp only [alongZ, List.map_cons, List.map_nil, List.prod_singleton, if_true, hl]; rw [map_mul, show GaussianInt.toComplex 2 = 2 from map_ofNat _ 2]
    show _ = ((against (alongZ σ [(l D, true)] : ℂ) : Circle) : ℂ)
    rw [against_is _ (by rw [e]; exact mul_ne_zero two_ne_zero g0), e, star_div₀, star_natCast, star_mul', show star (2 : ℂ) = 2 by simp, div_div_div_cancel_right₀ D0, mul_div_mul_left _ _ two_ne_zero]

/-! ## 7 and 8. The heading turn, and every complex map -/

/-- **a heading turn** of rings `j` and `k`, by what is read: after it `j` reads what `k` read with both outputs turned over, `k` reads what `j` read, and the rest read as before -/
def IsHeadingTurn (j k : Fin n) (h : Run n) : Prop := ∀ x : Reading n, run h x j = (!(x k).1, !(x k).2) ∧ run h x k = x j ∧ ∀ r, r ≠ j → r ≠ k → run h x r = x r

theorem run_turns (r : Fin n) (j : ℕ) (x : Reading n) : run (List.replicate j (.inl r) : Run n) x = Function.update x r (turn^[j] (x r)) := by
  induction j generalizing x with
  | zero => simp [run, steps]
  | succ j ih =>
    rw [List.replicate_succ, show run (Sum.inl r :: List.replicate j (.inl r)) x = run (List.replicate j (.inl r)) (step (Movers.mv n) (.inl r) x) from rfl, ih, Function.iterate_succ_apply]
    funext a; by_cases h : a = r
    · subst h; simp [step]
    · simp [step, h]

theorem there_is_a_heading_turn (j k : Fin n) (hjk : j ≠ k) : ∃ h : Run n, IsHeadingTurn j k h := by
  obtain ⟨u, hu⟩ := every_move_is_a_run (Equiv.swap j k)
  refine ⟨u ++ List.replicate 2 (.inl j), fun x => ?_⟩
  rw [run_append, run_turns, hu]
  refine ⟨?_, ?_, fun r h1 h2 => ?_⟩
  · rw [Function.update_self]; show turn^[2] (x (Equiv.swap j k j)) = _; rw [Equiv.swap_apply_left]; exact (by decide : ∀ p : Place, turn^[2] p = (!p.1, !p.2)) _
  · rw [Function.update_of_ne hjk.symm]; show x (Equiv.swap j k k) = _; rw [Equiv.swap_apply_right]
  · rw [Function.update_of_ne h1]; show x (Equiv.swap j k r) = _; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem heading_and_two {j k : Fin n} (hjk : j ≠ k) {h : Run n} (hh : IsHeadingTurn j k h) (x : Reading n) : run (h ++ List.replicate 2 (.inl j)) x = fun q => x (Equiv.swap j k q) := by
  obtain ⟨a, b, c⟩ := hh x
  rw [run_append, run_turns]; funext q
  by_cases h1 : q = j
  · subst h1; rw [Function.update_self, a, Equiv.swap_apply_left]; exact (by decide : ∀ p : Place, turn^[2] (!p.1, !p.2) = p) _
  · rw [Function.update_of_ne h1]
    by_cases h2 : q = k
    · subst h2; rw [b, Equiv.swap_apply_right]
    · rw [c q h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **7. The exchange of two rings is their heading turn, and then the first's own line crossed twice** -/
theorem r07_the_exchange_is_the_heading_turn_and_two_crossings (j k : Fin n) (hjk : j ≠ k) :
    ∃ h : Run n, IsHeadingTurn j k h ∧ ∀ x : Reading n, run (h ++ List.replicate 2 (.inl j)) x = fun q => x (Equiv.swap j k q) := by
  obtain ⟨h, hh⟩ := there_is_a_heading_turn j k hjk
  exact ⟨h, hh, heading_and_two hjk hh⟩

/-- **8. Each ring's own line, and the heading turns, generate every complex map** -/
theorem r08_own_lines_and_heading_turns_generate_every_complex_map : ∃ H : Fin n × Fin n → Run n, (∀ j k, j ≠ k → IsHeadingTurn j k (H (j, k))) ∧
    Algebra.adjoin ℝ ((Set.range fun r : Fin n => mat1 ([.inl r] : Run n)) ∪ {M | ∃ j k, j ≠ k ∧ mat1 (H (j, k)) = M}) = ⊤ := by
  classical
  choose H hH using fun p : Fin n × Fin n => (if h : p.1 = p.2 then ⟨[], fun e => absurd h e⟩ else (there_is_a_heading_turn p.1 p.2 h).imp fun _ hh _ => hh : ∃ h : Run n, p.1 ≠ p.2 → IsHeadingTurn p.1 p.2 h)
  refine ⟨H, fun j k hjk => hH (j, k) hjk, ?_⟩
  set G := Algebra.adjoin ℝ ((Set.range fun r : Fin n => mat1 ([.inl r] : Run n)) ∪ {M | ∃ j k, j ≠ k ∧ mat1 (H (j, k)) = M}) with hG
  have own : ∀ r, mat1 ([.inl r] : Run n) ∈ G := fun r => Algebra.subset_adjoin (.inl ⟨r, rfl⟩)
  have moves : ∀ τ : Equiv.Perm (Fin n), ∀ u : Run n, (∀ x : Reading n, run u x = fun a => x (τ a)) → mat1 u ∈ G := fun τ => by
    have hτ : τ ∈ Subgroup.closure {σ : Equiv.Perm (Fin n) | σ.IsSwap} := by rw [Equiv.Perm.closure_isSwap]; exact Subgroup.mem_top τ
    have one_run_one_matrix : ∀ u v : Run n, (∀ x, run u x = run v x) → mat1 u = mat1 v := fun u v h => mat_ext_vec _ _ fun x => by rw [← vec_run, ← vec_run, h]
    refine Subgroup.closure_induction (p := fun τ _ => ∀ u : Run n, (∀ x : Reading n, run u x = fun a => x (τ a)) → mat1 u ∈ G) ?_ ?_ ?_ ?_ hτ
    · rintro _ ⟨j, k, hjk, rfl⟩ u hu
      rw [one_run_one_matrix u (H (j, k) ++ List.replicate 2 (.inl j)) fun x => by rw [hu, heading_and_two hjk (hH (j, k) hjk)], mat1_append]
      refine G.mul_mem ?_ (Algebra.subset_adjoin (.inr ⟨j, k, hjk, rfl⟩))
      rw [show (List.replicate 2 (.inl j) : Run n) = [.inl j] ++ [.inl j] from rfl, mat1_append]; exact G.mul_mem (own j) (own j)
    · intro u hu; rw [one_run_one_matrix u [] fun x => by rw [hu]; rfl, mat1_nil]; exact G.one_mem
    · intro σ τ _ _ h1 h2 u hu
      obtain ⟨a, ha⟩ := every_move_is_a_run σ; obtain ⟨b, hb⟩ := every_move_is_a_run τ
      rw [one_run_one_matrix u (a ++ b) fun x => by rw [hu, run_append, hb, ha]; rfl, mat1_append]; exact G.mul_mem (h2 b hb) (h1 a ha)
    · intro σ _ h1 u hu
      obtain ⟨a, ha⟩ := every_move_is_a_run σ
      have pow : ∀ j : ℕ, ∃ v : Run n, (∀ x : Reading n, run v x = fun a => x ((σ ^ j) a)) ∧ mat1 v ∈ G := fun j => by
        induction j with
        | zero => exact ⟨[], fun x => rfl, by rw [mat1_nil]; exact G.one_mem⟩
        | succ j ih => obtain ⟨v, hv, hm⟩ := ih; exact ⟨a ++ v, fun x => by rw [run_append, hv, ha, pow_succ']; rfl, by rw [mat1_append]; exact G.mul_mem hm (h1 a ha)⟩
      obtain ⟨v, hv, hm⟩ := pow (orderOf σ - 1)
      rw [one_run_one_matrix u v fun x => by rw [hu, hv, show σ ^ (orderOf σ - 1) = σ⁻¹ from (inv_eq_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one])).symm]]; exact hm
  rw [eq_top_iff, ← (clauses3 n).generated]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨u, rfl⟩
  induction u with
  | nil => rw [mat1_nil]; exact G.one_mem
  | cons s u ih =>
    rw [← List.singleton_append, mat1_append]
    refine G.mul_mem ih ?_
    rcases s with r | j
    · exact own r
    · exact moves (Movers.mv n j) _ fun x => rfl

/-! ## 9 and 10. K2 on numbers, and on the raw form's two sides -/

/-- **what a run does, in whole Gaussian numbers** -/
noncomputable def wholes (u : Run n) : Matrix (Fin n) (Fin n) GaussianInt := (mat_whole [u]).choose
theorem wholes_is (u : Run n) : (wholes u).map GaussianInt.toComplex = mat1 u := by rw [← mat_single]; exact (mat_whole [u]).choose_spec

/-- the two-ended score of a map, `x` in and `y` out; the state at `x` reading `E`; a number's size; and the reading as a ratio -/
def scoreZ (x y : Fin n → GaussianInt) (X : Matrix (Fin n) (Fin n) GaussianInt) : ℤ := (star y ⬝ᵥ (X *ᵥ x)).re
def readZ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt) : ℤ := scoreZ x x E
def sizeZ (x : Fin n → GaussianInt) : ℤ := readZ x 1
def readQ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt) : ℚ := (readZ x E : ℚ) / (sizeZ x : ℚ)

/-- whole numbers as complex ones -/
def up (x : Fin n → GaussianInt) : Fin n → ℂ := fun r => (x r : ℂ)

omit [Movers] in
theorem up_mul (X : Matrix (Fin n) (Fin n) GaussianInt) (x : Fin n → GaussianInt) : up (X *ᵥ x) = X.map GaussianInt.toComplex *ᵥ up x := by
  funext r; simp only [up, mulVec, dotProduct, map_sum, map_mul, map_apply]
omit [Movers] in
theorem up_star (z : GaussianInt) : ((star z : GaussianInt) : ℂ) = star (z : ℂ) := GaussianInt.toComplex_star z
omit [Movers] in
theorem map_adj (X : Matrix (Fin n) (Fin n) GaussianInt) : (Xᴴ).map GaussianInt.toComplex = (X.map GaussianInt.toComplex)ᴴ := by ext a b; simp [conjTranspose_apply, up_star]
omit [Movers] in
theorem map_inj {X Y : Matrix (Fin n) (Fin n) GaussianInt} (h : X.map GaussianInt.toComplex = Y.map GaussianInt.toComplex) : X = Y := by
  ext1 a b; exact GaussianInt.toComplex_injective (congrFun (congrFun h a) b)
omit [Movers] in
theorem score_up (x y : Fin n → GaussianInt) (X : Matrix (Fin n) (Fin n) GaussianInt) : (scoreZ x y X : ℝ) = (star (up y) ⬝ᵥ X.map GaussianInt.toComplex *ᵥ up x).re := by
  rw [scoreZ, GaussianInt.intCast_re, ← up_mul]; congr 1
  simp only [dotProduct, map_sum, map_mul, Pi.star_apply, up_star, up]
omit [Movers] in
theorem size_up (x : Fin n → GaussianInt) : (sizeZ x : ℝ) = (star (up x) ⬝ᵥ up x).re := by
  rw [sizeZ, readZ, score_up, show (1 : Matrix (Fin n) (Fin n) GaussianInt).map GaussianInt.toComplex = 1 from Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

/-- any family's number is twice whole numbers over one and `i` times a common one; so whole numbers tell all that families do -/
theorem whole_numbers_tell (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (h : ∀ x : Fin n → GaussianInt, 0 ≤ (star (up x) ⬝ᵥ A *ᵥ up x).re) : A.PosSemidef := by
  refine form_tells A hA fun P => ?_
  have : ∃ x : Fin n → GaussianInt, up x = num P := by
    refine ⟨fun r => ⟨count P (r, false), count P (r, true)⟩, funext fun r => ?_⟩
    rw [number_and_counts]; simp [up, GaussianInt.toComplex_def]
  obtain ⟨x, hx⟩ := this; rw [← hx]; exact h x

omit [Movers] in
theorem scores_tell_whole (X : Matrix (Fin n) (Fin n) GaussianInt) (h : ∀ x y, scoreZ x y X = 0) : X = 0 := by
  ext1 a b
  have e : ∀ z : GaussianInt, (star z * X a b).re = 0 := fun z => by
    have := h (Pi.single b 1) (Pi.single a z)
    simpa [scoreZ, mulVec_single, dotProduct, Pi.single_apply, apply_ite] using this
  have h1 := e 1; have h2 := e ⟨0, 1⟩
  apply Zsqrtd.ext
  · simpa using h1
  · simpa using h2

omit [Movers] in
theorem readZ_unit (c : GaussianInt) (hc : star c * c = 1) (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt) : readZ (c • x) E = readZ x E := by
  rw [readZ, readZ, scoreZ, scoreZ, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc, one_mul]

omit [Movers] in
/-- what a number reads on every matrix tells it, but for one common unit; said here of two numbers' products of parts -/
theorem parts_told {x y : Fin n → GaussianInt} (h : ∀ E, readZ x E = readZ y E) (a b : Fin n) : star (x a) * x b = star (y a) * y b := by
  have e : ∀ (x : Fin n → GaussianInt) (z : GaussianInt), readZ x (single a b z) = (star (x a) * (z * x b)).re := fun x z => by
    rw [readZ, scoreZ, single_mulVec, dotProduct_comm]
    rw [show (Function.update (0 : Fin n → GaussianInt) a (z * x b)) = Pi.single a (z * x b) from rfl, dotProduct_comm, dotProduct_single, Pi.star_apply]
  have h1 := h (single a b 1); have h2 := h (single a b ⟨0, 1⟩)
  rw [e, e] at h1 h2
  apply Zsqrtd.ext
  · simpa using h1
  · simp at h2 ⊢; linarith

theorem wholes_append (u v : Run n) : wholes (u ++ v) = wholes v * wholes u := map_inj (by rw [wholes_is, Matrix.map_mul, wholes_is, wholes_is, mat1_append])
theorem wholes_nil : wholes ([] : Run n) = 1 := map_inj (by rw [wholes_is, mat1_nil, Matrix.map_one _ (map_zero _) (map_one _)])
theorem wholes_unitary (u : Run n) : (wholes u)ᴴ * wholes u = 1 := map_inj (by rw [Matrix.map_mul, map_adj, wholes_is, mat1_unitary, Matrix.map_one _ (map_zero _) (map_one _)])
theorem wholes_knock (u : Run n) : wholes (u ++ knock n) = (⟨0, 1⟩ : GaussianInt) • wholes u := map_inj (by
  rw [wholes_is, mat1_append, mat1_knock]; ext a b
  have := congrFun (congrFun (wholes_is u) a) b
  simp only [map_apply] at this
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, ← this, map_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, show GaussianInt.toComplex ⟨0, 1⟩ = I by simp [GaussianInt.toComplex_def]])

/-- some entry of a run is a unit -/
theorem a_unit_entry (u : Run n) (r : Fin n) : ∃ a, star (wholes u a r) * wholes u a r = 1 := by
  have h := congrFun (congrFun (wholes_unitary u) r) r
  simp only [mul_apply, conjTranspose_apply, one_apply_eq] at h
  have nn : ∀ z : GaussianInt, star z * z = ⟨z.re * z.re + z.im * z.im, 0⟩ := fun z => by apply Zsqrtd.ext <;> simp <;> ring
  have hr := congrArg Zsqrtd.re h
  simp only [nn] at hr
  rw [show (∑ a, (⟨(wholes u a r).re * (wholes u a r).re + (wholes u a r).im * (wholes u a r).im, 0⟩ : GaussianInt)).re = ∑ a, ((wholes u a r).re * (wholes u a r).re + (wholes u a r).im * (wholes u a r).im) from map_sum (AddMonoidHom.mk' (fun z : GaussianInt => z.re) fun _ _ => rfl) _ _] at hr
  have pos : ∀ a, 0 ≤ (wholes u a r).re * (wholes u a r).re + (wholes u a r).im * (wholes u a r).im := fun a => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  by_contra hn; push Not at hn
  have zero : ∀ a, (wholes u a r).re * (wholes u a r).re + (wholes u a r).im * (wholes u a r).im = 0 := fun a => by
    have le := Finset.single_le_sum (f := fun a => (wholes u a r).re * (wholes u a r).re + (wholes u a r).im * (wholes u a r).im) (fun a _ => pos a) (Finset.mem_univ a)
    rw [hr] at le
    have ne : (wholes u a r).re * (wholes u a r).re + (wholes u a r).im * (wholes u a r).im ≠ 1 := fun e => hn a (by rw [nn, e]; rfl)
    have := pos a; have le' : (wholes u a r).re * (wholes u a r).re + (wholes u a r).im * (wholes u a r).im ≤ 1 := by simpa using le
    omega
  simp only [zero, Finset.sum_const_zero] at hr
  exact absurd hr (by decide)

/-- two runs that no state's readings tell apart are one, but for a common unit -/
theorem one_unit (u u' : Run n) : (∀ x E, readZ (wholes u *ᵥ x) E = readZ (wholes u' *ᵥ x) E) ↔ ∃ c : GaussianInt, star c * c = 1 ∧ wholes u = c • wholes u' := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, by simp, Subsingleton.elim _ _⟩
    have pol : ∀ a b r s, star (wholes u a r) * wholes u b s = star (wholes u' a r) * wholes u' b s := fun a b r s => by
      have col : ∀ (w : Run n) (z : GaussianInt) (a : Fin n), (wholes w *ᵥ (Pi.single r 1 + Pi.single s z)) a = wholes w a r + wholes w a s * z := fun w z a => by
        rw [mulVec_add, Pi.add_apply, mulVec_single, mulVec_single]; simp
      have col1 : ∀ (w : Run n) (r a : Fin n), (wholes w *ᵥ (Pi.single r 1)) a = wholes w a r := fun w r a => by rw [mulVec_single]; simp
      have p0 := parts_told (h (Pi.single r 1)) a b; have p1 := parts_told (h (Pi.single s 1)) a b
      have p2 := parts_told (h (Pi.single r 1 + Pi.single s 1)) a b; have p3 := parts_told (h (Pi.single r 1 + Pi.single s ⟨0, 1⟩)) a b
      simp only [col, col1] at p0 p1 p2 p3
      have ii : star (⟨0, 1⟩ : GaussianInt) = ⟨0, -1⟩ := rfl
      simp only [star_add, star_mul', star_one, mul_one, ii] at p2 p3
      have two : (2 : GaussianInt) * (star (wholes u a r) * wholes u b s) = 2 * (star (wholes u' a r) * wholes u' b s) := by
        have j : (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = -1 := rfl
        have j' : (⟨0, 1⟩ : GaussianInt) * ⟨0, -1⟩ = 1 := rfl
        have k : (⟨0, -1⟩ : GaussianInt) = -⟨0, 1⟩ := rfl
        rw [k] at p3 j'
        linear_combination p2 - (⟨0, 1⟩ : GaussianInt) * p3 - (1 - (⟨0, 1⟩ : GaussianInt)) * p0 - (1 - (⟨0, 1⟩ : GaussianInt)) * p1 + (star (wholes u a r) * wholes u b s - star (wholes u' a r) * wholes u' b s - star (wholes u a s) * wholes u b r + star (wholes u' a s) * wholes u' b r - (⟨0, 1⟩ : GaussianInt) * star (wholes u a s) * wholes u b s + (⟨0, 1⟩ : GaussianInt) * star (wholes u' a s) * wholes u' b s) * j
      exact mul_left_cancel₀ (by decide) two
    let r : Fin n := ⟨0, hn⟩
    obtain ⟨a, ha⟩ := a_unit_entry u r
    refine ⟨wholes u a r * star (wholes u' a r), ?_, ?_⟩
    · have e := pol a a r r; rw [ha] at e
      rw [star_mul', star_star]; linear_combination (star (wholes u' a r) * wholes u' a r) * ha + (-1 : GaussianInt) * e
    · ext1 b s
      rw [Matrix.smul_apply, smul_eq_mul]
      have e := pol a b r s
      linear_combination (-(wholes u b s)) * ha + (wholes u a r) * e
  · rintro ⟨c, hc, e⟩ x E; rw [e, smul_mulVec]; exact readZ_unit c hc _ E

/-- **9. K2 on numbers** -/
theorem r09_K2_on_numbers (n : ℕ) :
    (∀ x : Fin n → GaussianInt, ∃ F : Fam n, num F = fun r => 2 * ((x r : GaussianInt) : ℂ)) ∧
    (∀ X : Matrix (Fin n) (Fin n) GaussianInt, (∀ x y, scoreZ x y X = 0) ↔ X = 0) ∧
    (∀ M : Matrix (Fin n) (Fin n) GaussianInt, (2 : ℤ) • M ∈ Submodule.span ℤ (Set.range (wholes (n := n)))) ∧
    (∀ u : Run n, ∃ v : Run n, (∀ x : Reading n, run v (run u x) = x) ∧ wholes v = (wholes u)ᴴ) ∧
    (∀ c : GaussianInt, c ≠ 0 → ∀ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt), readQ (c • x) E = readQ x E) ∧
    (∀ u u' : Run n, (∀ x E, readZ (wholes u *ᵥ x) E = readZ (wholes u' *ᵥ x) E) ↔ ∃ c : GaussianInt, star c * c = 1 ∧ wholes u = c • wholes u') ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, readZ x E = sizeZ x) → E = 1) ∧
    (∀ x : Fin n → GaussianInt, x ≠ 0 → readQ x 1 = 1) ∧
    (∀ (E : Matrix (Fin n) (Fin n) GaussianInt) (t : ℤ), ∀ x : Fin n → GaussianInt, readZ ((⟨0, 1⟩ : GaussianInt) • x) E = t ↔ readZ x E = t) ∧
    (∀ A : Matrix (Fin n) (Fin n) GaussianInt, (A.map GaussianInt.toComplex).PosSemidef ↔ Aᴴ = A ∧ ∀ x, 0 ≤ readZ x A) ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, 0 ≤ readZ x E ∧ readZ x E ≤ sizeZ x) → (E.map GaussianInt.toComplex).PosSemidef ∧ ((1 - E).map GaussianInt.toComplex).PosSemidef) ∧
    (∀ (s : Finset ℕ) (E : ℕ → Matrix (Fin n) (Fin n) GaussianInt), (∀ k ∈ s, (E k)ᴴ = E k) → ∑ k ∈ s, E k = 1 → (∀ k ∈ s, ∀ x, 0 ≤ readZ x (E k)) →
      ∀ k ∈ s, ((E k).map GaussianInt.toComplex).PosSemidef ∧ ((1 - E k).map GaussianInt.toComplex).PosSemidef) ∧
    (∀ (X0 : Set (Fin n → GaussianInt)) (E0 : Set (Matrix (Fin n) (Fin n) GaussianInt)) (u u' : Run n),
      (∀ s p : Run n, ∀ x ∈ X0, ∀ E ∈ E0, readZ ((wholes ((s ++ u) ++ p)) *ᵥ x) E = readZ ((wholes ((s ++ u') ++ p)) *ᵥ x) E) →
      ∀ a b s p : Run n, ∀ x ∈ X0, ∀ E ∈ E0, readZ ((wholes ((s ++ ((a ++ u) ++ b)) ++ p)) *ᵥ x) E = readZ ((wholes ((s ++ ((a ++ u') ++ b)) ++ p)) *ᵥ x) E) ∧
    (∀ (X0 Y0 : Set (Fin n → GaussianInt)) (u u' : Run n),
      (∀ s p : Run n, ∀ x ∈ X0, ∀ y ∈ Y0, scoreZ x y (wholes ((s ++ u) ++ p)) = scoreZ x y (wholes ((s ++ u') ++ p))) →
      ∀ a b s p : Run n, ∀ x ∈ X0, ∀ y ∈ Y0, scoreZ x y (wholes ((s ++ ((a ++ u) ++ b)) ++ p)) = scoreZ x y (wholes ((s ++ ((a ++ u') ++ b)) ++ p))) ∧
    (∀ u u' : Run n, (∀ (s p : Run n) (x : Fin n → GaussianInt) E, readZ ((wholes ((s ++ u) ++ p)) *ᵥ x) E = readZ ((wholes ((s ++ u') ++ p)) *ᵥ x) E) ↔
      ∀ x E, readZ (wholes u *ᵥ x) E = readZ (wholes u' *ᵥ x) E) ∧
    (∀ u u' : Run n, (∀ (s p : Run n) (x y : Fin n → GaussianInt), scoreZ x y (wholes ((s ++ u) ++ p)) = scoreZ x y (wholes ((s ++ u') ++ p))) ↔ wholes u = wholes u') ∧
    (∀ X : Matrix (Fin n) (Fin n) GaussianInt,
      X ∈ Submodule.span ℤ {D | ∃ u u' : Run n, (∀ x E, readZ (wholes u *ᵥ x) E = readZ (wholes u' *ᵥ x) E) ∧ D = wholes u - wholes u'} ↔ ∃ Y ∈ Submodule.span ℤ (Set.range (wholes (n := n))), X = (⟨1, -1⟩ : GaussianInt) • Y) := by
  have herm : ∀ A : Matrix (Fin n) (Fin n) GaussianInt, Aᴴ = A ↔ (A.map GaussianInt.toComplex).IsHermitian := fun A => by
    rw [IsHermitian, ← map_adj]; exact ⟨fun h => by rw [h], fun h => map_inj h⟩
  have psd : ∀ A : Matrix (Fin n) (Fin n) GaussianInt, (A.map GaussianInt.toComplex).PosSemidef ↔ Aᴴ = A ∧ ∀ x, 0 ≤ readZ x A := fun A => by
    refine ⟨fun h => ⟨(herm A).2 h.1, fun x => ?_⟩, fun ⟨h, p⟩ => whole_numbers_tell _ ((herm A).1 h) fun x => ?_⟩
    · have := (Complex.le_def.mp (h.dotProduct_mulVec_nonneg (up x))).1
      rw [← score_up] at this; exact_mod_cast this
    · rw [← score_up]; exact_mod_cast p x
  have less : ∀ (x : Fin n → GaussianInt) (E : Matrix (Fin n) (Fin n) GaussianInt), readZ x (1 - E) = sizeZ x - readZ x E := fun x E => by
    simp only [readZ, sizeZ, scoreZ, sub_mulVec, dotProduct_sub, Zsqrtd.re_sub]
  have half : ∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, 0 ≤ readZ x E ∧ readZ x E ≤ sizeZ x) → (E.map GaussianInt.toComplex).PosSemidef ∧ ((1 - E).map GaussianInt.toComplex).PosSemidef := fun E hE h =>
    ⟨(psd E).2 ⟨hE, fun x => (h x).1⟩, (psd _).2 ⟨by rw [conjTranspose_sub, conjTranspose_one, hE], fun x => by rw [less]; have := (h x).2; omega⟩⟩
  have sizepos : ∀ x : Fin n → GaussianInt, x ≠ 0 → 0 < sizeZ x := fun x hx => by
    have : (0 : ℝ) < sizeZ x := by
      rw [size_up]
      refine lt_of_le_of_ne (by rw [size_nonneg]; exact Finset.sum_nonneg fun _ _ => normSq_nonneg _) fun h0 => hx ?_
      have := (size_zero _).mp h0.symm
      funext r; exact GaussianInt.toComplex_injective (by simpa [up] using congrFun this r)
    exact_mod_cast this
  have units : ∀ c : GaussianInt, star c * c = 1 → c = 1 ∨ c = -1 ∨ c = ⟨0, 1⟩ ∨ c = ⟨0, -1⟩ := fun c hc => by
    have h := congrArg Zsqrtd.re hc
    simp at h
    have a1 : c.re * c.re ≤ 1 := by nlinarith [mul_self_nonneg c.im]
    have a2 : c.im * c.im ≤ 1 := by nlinarith [mul_self_nonneg c.re]
    have b1 : -1 ≤ c.re ∧ c.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have b2 : -1 ≤ c.im ∧ c.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨x, y⟩ := c
    simp only at h b1 b2
    obtain ⟨l1, l2⟩ := b1; obtain ⟨l3, l4⟩ := b2
    interval_cases x <;> interval_cases y <;> simp_all [Zsqrtd.ext_iff]
  refine ⟨every_number, fun X => ⟨scores_tell_whole X, fun h x y => by rw [h, scoreZ]; simp⟩, fun M => ?_, fun u => ⟨goBack u, fun x => (goBack_does u x).1, map_inj (by rw [wholes_is, map_adj, wholes_is, goBack_is])⟩,
    fun c hc x E => ?_, one_unit, fun E hE h => ?_, fun x hx => ?_, fun E t x => by rw [readZ_unit _ rfl], psd, half, fun s E h1 h2 h3 k hk => ?_, fun X0 E0 u u' h a b s p x hx E hE => ?_,
    fun X0 Y0 u u' h a b s p x hx y hy => ?_, fun u u' => ⟨fun h x E => by simpa using h [] [] x E, fun h s p x E => ?_⟩, fun u u' => ⟨fun h => ?_, fun h s p x y => ?_⟩, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨S, hS⟩ := every_doubled M
    have : (2 : ℤ) • M = (S.map wholes).sum := map_inj (by
      have e : ∀ S : Merged n, ((S.map wholes).sum).map GaussianInt.toComplex = mat S := fun S => by
        induction S with
        | nil => ext a b; simp [mat]
        | cons u S ih => rw [List.map_cons, List.sum_cons, Matrix.map_add _ (map_add _), wholes_is, ih, mat_cons]
      rw [e, hS]; ext a b; rw [map_apply, Matrix.smul_apply, map_zsmul, Matrix.smul_apply, map_apply, zsmul_eq_mul, smul_eq_mul]; norm_num)
    rw [this]; exact list_sum_mem fun x hx => by obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx; exact Submodule.subset_span ⟨u, rfl⟩
  · have sm : ∀ E, readZ (c • x) E = (star c * c).re * readZ x E := fun E => by
      rw [readZ, readZ, scoreZ, scoreZ, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have im0 : (star c * c).im = 0 := by simp; ring
      rw [Zsqrtd.re_mul, im0]; ring
    have ne : ((star c * c).re : ℚ) ≠ 0 := by
      have : (star c * c).re ≠ 0 := fun h => hc (by
        have e : c.re * c.re + c.im * c.im = 0 := by simpa using h
        apply Zsqrtd.ext <;> simp <;> nlinarith [mul_self_nonneg c.re, mul_self_nonneg c.im])
      exact_mod_cast this
    rw [readQ, readQ, sizeZ, sizeZ, sm, sm]; push_cast; exact mul_div_mul_left _ _ ne
  · have a := (psd E).2 ⟨hE, fun x => by rw [h x]; rcases eq_or_ne x 0 with rfl | hx; exacts [by simp [sizeZ, readZ, scoreZ], (sizepos x hx).le]⟩
    have z1 : (1 - E) = 0 := by
      have p1 := (psd (1 - E)).2 ⟨by rw [conjTranspose_sub, conjTranspose_one, hE], fun x => by rw [less, h x]; omega⟩
      have p2 := (psd (E - 1)).2 ⟨by rw [conjTranspose_sub, conjTranspose_one, hE], fun x => by have := less x E; have e : readZ x (E - 1) = -readZ x (1 - E) := by { simp only [readZ, scoreZ, sub_mulVec, dotProduct_sub, Zsqrtd.re_sub]; ring }; rw [e, this, h x]; omega⟩
      have t : ((1 - E).map GaussianInt.toComplex).trace = 0 := le_antisymm (by
        have := p2.trace_nonneg
        rw [show (E - 1).map GaussianInt.toComplex = -((1 - E).map GaussianInt.toComplex) by ext a b; simp, trace_neg, neg_nonneg] at this; exact this) p1.trace_nonneg
      exact map_inj (by rw [p1.trace_eq_zero_iff.mp t]; ext a b; simp)
    exact (sub_eq_zero.mp z1).symm
  · rw [readQ, show readZ x 1 = sizeZ x from rfl, div_self]; exact_mod_cast (sizepos x hx).ne'
  · refine half _ (h1 k hk) fun x => ⟨h3 k hk x, ?_⟩
    have add : ∀ s : Finset ℕ, readZ x (∑ k ∈ s, E k) = ∑ k ∈ s, readZ x (E k) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp [readZ, scoreZ]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp only [readZ, scoreZ, add_mulVec, dotProduct_add, Zsqrtd.re_add]
    have := add s; rw [h2] at this
    rw [show sizeZ x = readZ x 1 from rfl, this]; exact Finset.single_le_sum (f := fun k => readZ x (E k)) (fun j hj => h3 j hj x) hk
  · have := h (s ++ a) (b ++ p) x hx E hE; simpa only [List.append_assoc] using this
  · have := h (s ++ a) (b ++ p) x hx y hy; simpa only [List.append_assoc] using this
  · obtain ⟨c, hc, e⟩ := (one_unit u u').1 h
    refine (one_unit _ _).2 ⟨c, hc, ?_⟩ x E
    rw [wholes_append, wholes_append, wholes_append, wholes_append, e, Matrix.smul_mul, Matrix.mul_smul]
  · refine sub_eq_zero.mp (scores_tell_whole _ fun x y => ?_)
    have := h [] [] x y; simp only [List.nil_append, List.append_nil] at this
    simp only [scoreZ, sub_mulVec, dotProduct_sub, Zsqrtd.re_sub] at this ⊢; omega
  · rw [wholes_append, wholes_append, wholes_append, wholes_append, h]
  · refine Submodule.span_induction (p := fun X _ => ∃ Y ∈ Submodule.span ℤ (Set.range (wholes (n := n))), X = (⟨1, -1⟩ : GaussianInt) • Y) ?_ ⟨0, Submodule.zero_mem _, by simp⟩ ?_ ?_ h
    · rintro _ ⟨u, u', h, rfl⟩
      obtain ⟨c, hc, e⟩ := (one_unit u u').1 h
      have w := Submodule.subset_span (R := ℤ) (Set.mem_range_self (f := wholes (n := n)) u')
      have wi : (⟨0, 1⟩ : GaussianInt) • wholes u' ∈ Submodule.span ℤ (Set.range (wholes (n := n))) := by rw [← wholes_knock]; exact Submodule.subset_span ⟨_, rfl⟩
      rcases units c hc with rfl | rfl | rfl | rfl
      · exact ⟨0, Submodule.zero_mem _, by rw [e]; simp⟩
      · refine ⟨-(wholes u' + (⟨0, 1⟩ : GaussianInt) • wholes u'), Submodule.neg_mem _ (Submodule.add_mem _ w wi), ?_⟩
        rw [e]; ext1 a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, smul_eq_mul]
        have : (⟨1, -1⟩ : GaussianInt) * (1 + ⟨0, 1⟩) = 2 := rfl
        linear_combination (wholes u' a b) * this
      · refine ⟨-wholes u', Submodule.neg_mem _ w, ?_⟩
        rw [e]; ext1 a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
        have : (⟨1, -1⟩ : GaussianInt) = 1 - ⟨0, 1⟩ := rfl
        rw [this]; ring
      · refine ⟨-((⟨0, 1⟩ : GaussianInt) • wholes u'), Submodule.neg_mem _ wi, ?_⟩
        rw [e]; ext1 a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
        have : (⟨1, -1⟩ : GaussianInt) * ⟨0, 1⟩ = 1 - ⟨0, -1⟩ := rfl
        linear_combination (wholes u' a b) * this
    · rintro _ _ _ _ ⟨Y, hY, rfl⟩ ⟨Y', hY', rfl⟩; exact ⟨Y + Y', Submodule.add_mem _ hY hY', by rw [smul_add]⟩
    · rintro t _ _ ⟨Y, hY, rfl⟩; exact ⟨t • Y, Submodule.smul_mem _ _ hY, by rw [smul_comm]⟩
  · rintro ⟨Y, hY, rfl⟩
    refine Submodule.span_induction (p := fun Y _ => (⟨1, -1⟩ : GaussianInt) • Y ∈ Submodule.span ℤ {D | ∃ u u' : Run n, (∀ x E, readZ (wholes u *ᵥ x) E = readZ (wholes u' *ᵥ x) E) ∧ D = wholes u - wholes u'}) ?_ (by simp) ?_ ?_ hY
    · rintro _ ⟨u, rfl⟩
      refine Submodule.subset_span ⟨u, u ++ knock n, (one_unit _ _).2 ⟨⟨0, -1⟩, rfl, ?_⟩, ?_⟩
      · rw [wholes_knock, smul_smul]; show _ = (1 : GaussianInt) • _; rw [one_smul]
      · rw [wholes_knock]; ext1 a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        have : (⟨1, -1⟩ : GaussianInt) = 1 - ⟨0, 1⟩ := rfl
        rw [this]; ring
    · intro a b _ _ ha hb; rw [smul_add]; exact Submodule.add_mem _ ha hb
    · intro t a _ ha; rw [smul_comm]; exact Submodule.smul_mem _ _ ha

/-- the raw form's two sides at each ring, off a family: how often each output of the ring stands marked, less how often not -/
def sides (F : Fam n) : Fin n → ℤ × ℤ := fun r => (count F (r, false), count F (r, true))
/-- once round the strip: the sides change places, and one is turned over -/
def onceRound (x : ℤ × ℤ) : ℤ × ℤ := (-x.2, x.1)
/-- a ring's two sides as one whole number, and all of them -/
def gaussOf (x : ℤ × ℤ) : GaussianInt := ⟨x.1, x.2⟩
def gaussN (x : Fin n → ℤ × ℤ) : Fin n → GaussianInt := fun r => gaussOf (x r)
/-- what a run does to any two sides -/
noncomputable def onSides (u : Run n) (x : Fin n → ℤ × ℤ) : Fin n → ℤ × ℤ := fun r => (((wholes u *ᵥ gaussN x) r).re, ((wholes u *ᵥ gaussN x) r).im)
/-- what is read on them -/
def readS (x : Fin n → ℤ × ℤ) (E : Matrix (Fin n) (Fin n) GaussianInt) : ℤ := readZ (gaussN x) E

omit [Movers] in
theorem gaussN_bijective : Function.Bijective (gaussN (n := n)) :=
  ⟨fun x y h => funext fun r => Prod.ext (congrArg Zsqrtd.re (congrFun h r)) (congrArg Zsqrtd.im (congrFun h r)), fun z => ⟨fun r => ((z r).re, (z r).im), rfl⟩⟩
omit [Movers] in
theorem up_injective : Function.Injective (up (n := n)) := fun x y h => funext fun r => GaussianInt.toComplex_injective (congrFun h r)
/-- a family's sides are its number -/
theorem sides_are_the_number (F : Fam n) : up (gaussN (sides F)) = num F := by
  funext r; rw [number_and_counts]; simp [up, gaussN, gaussOf, sides, GaussianInt.toComplex_def]

/-- **10. K2 read on the raw form's two sides.** What a run does to them is what is counted after it -/
theorem r10_K2_read_on_the_two_sides (n : ℕ) :
    (∀ x : ℤ × ℤ, gaussOf (onceRound x) = ⟨0, 1⟩ * gaussOf x) ∧
    (∀ (u : Run n) (F : Fam n), sides (after [u] F) = onSides u (sides F)) ∧
    (∀ (F : Fam n) (r : Fin n), sides (after [knock n] F) r = onceRound (sides F r)) ∧
    Function.Bijective (gaussN (n := n)) ∧
    (∀ u u' : Run n, (∀ x E, readS (onSides u x) E = readS (onSides u' x) E) ↔ ∃ c : GaussianInt, star c * c = 1 ∧ wholes u = c • wholes u') ∧
    (∀ E : Matrix (Fin n) (Fin n) GaussianInt, Eᴴ = E → (∀ x, readS x E = readS x 1) → E = 1) ∧
    (∀ A : Matrix (Fin n) (Fin n) GaussianInt, (A.map GaussianInt.toComplex).PosSemidef ↔ Aᴴ = A ∧ ∀ x, 0 ≤ readS x A) := by
  obtain ⟨_, _, _, _, _, _, one, _, _, psd, _⟩ := r09_K2_on_numbers n
  have rd : ∀ x : ℤ × ℤ, gaussOf (onceRound x) = ⟨0, 1⟩ * gaussOf x := fun x => by apply Zsqrtd.ext <;> simp [gaussOf, onceRound]
  have on : ∀ (u : Run n) x, gaussN (onSides u x) = wholes u *ᵥ gaussN x := fun u x => rfl
  have run : ∀ (u : Run n) (F : Fam n), sides (after [u] F) = onSides u (sides F) := fun u F => gaussN_bijective.1 (up_injective (by
    rw [on, up_mul, sides_are_the_number, sides_are_the_number, num_after, mat_single, wholes_is]))
  refine ⟨rd, run, fun F r => ?_, gaussN_bijective, fun u u' => ⟨fun h => (one_unit u u').1 fun x E => ?_, fun h x E => ?_⟩, fun E hE h => one E hE fun x => ?_, fun A => ?_⟩
  · suffices h : sides (after [knock n] F) = fun r => onceRound (sides F r) from congrFun h r
    refine gaussN_bijective.1 (up_injective ?_)
    rw [sides_are_the_number, (r05_the_fields_end (fun _ : Unit => F)).1 (), ← sides_are_the_number]
    funext r; simp only [up, gaussN, Pi.smul_apply, smul_eq_mul]
    rw [rd, map_mul, show GaussianInt.toComplex ⟨0, 1⟩ = I by simp [GaussianInt.toComplex_def]]
  · obtain ⟨y, rfl⟩ := gaussN_bijective.2 x; have := h y E; rwa [readS, readS, on, on] at this
  · rw [readS, readS, on, on]; exact (one_unit u u').2 h _ E
  · obtain ⟨y, rfl⟩ := gaussN_bijective.2 x; exact h y
  · rw [psd]; refine and_congr_right fun _ => ⟨fun h x => h _, fun h x => ?_⟩
    obtain ⟨y, rfl⟩ := gaussN_bijective.2 x; exact h y

/-! ## 11. K1 on tallies -/

/-- the score on the real span of the numbers -/
noncomputable def scoreT (e p : Fin n → ℂ) : ℝ := ∑ i, (star (e i) * p i).re
/-- the reading across the common knock -/
noncomputable def acrossKnockT (e p : Fin n → ℂ) : ℝ := scoreT e fun i => I * p i

/-- **11. K1 on tallies.** The class a run prepares from ring `r` is its column there, and the completed score of one run with another is read at ring `r`.
The score is bilinear, tells every vector on either side, is nought on a vector with itself only at nought, and is what is scored; the classes fill the space; across the knock it is alternating;
and the two are the parts of one complex number -/
theorem r11_K1_on_tallies (r : Fin n) :
    ((∀ e e' p : Fin n → ℂ, scoreT (e + e') p = scoreT e p + scoreT e' p) ∧ (∀ (t : ℝ) (e p : Fin n → ℂ), scoreT (t • e) p = t * scoreT e p) ∧
      (∀ e p p' : Fin n → ℂ, scoreT e (p + p') = scoreT e p + scoreT e p') ∧ (∀ (t : ℝ) (e p : Fin n → ℂ), scoreT e (t • p) = t * scoreT e p)) ∧
    ((∀ e : Fin n → ℂ, (∀ p, scoreT e p = 0) → e = 0) ∧ (∀ p : Fin n → ℂ, (∀ e, scoreT e p = 0) → p = 0)) ∧
    ((∀ x : Fin n → ℂ, 0 ≤ scoreT x x) ∧ (∀ x : Fin n → ℂ, scoreT x x = 0 → x = 0)) ∧
    (∀ v w : Run n, scoreT (fun i => mat1 v i r) (fun i => mat1 w i r) = readZ (Pi.single r 1) ((wholes v)ᴴ * wholes w)) ∧
    Submodule.span ℝ (Set.range fun (w : Run n) i => mat1 w i r) = ⊤ ∧
    (∀ e p : Fin n → ℂ, acrossKnockT e p = -acrossKnockT p e) ∧
    (∀ e p : Fin n → ℂ, star e ⬝ᵥ p = (scoreT e p : ℂ) - I * acrossKnockT e p) ∧
    (∀ x y : Fin n → GaussianInt, scoreT (up y) (up x) = (scoreZ x y 1 : ℝ)) := by
  have dot : ∀ e p : Fin n → ℂ, scoreT e p = (star e ⬝ᵥ p).re := fun e p => by rw [scoreT, dotProduct, re_sum]; rfl
  have self_ : ∀ x : Fin n → ℂ, scoreT x x = 0 → x = 0 := fun x h => (size_zero _).mp (by rw [← dot]; exact h)
  have sym : ∀ e p : Fin n → ℂ, scoreT e p = scoreT p e := fun e p => by rw [scoreT, scoreT]; exact Finset.sum_congr rfl fun i _ => by simp; ring
  refine ⟨⟨fun e e' p => ?_, fun t e p => ?_, fun e p p' => ?_, fun t e p => ?_⟩, ⟨fun e h => self_ e (h e), fun p h => self_ p (h p)⟩, ⟨fun x => ?_, self_⟩, fun v w => ?_, ?_, fun e p => ?_, fun e p => ?_, fun x y => ?_⟩
  · simp only [scoreT, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp; ring
  · simp only [scoreT, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring
  · simp only [scoreT, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp; ring
  · simp only [scoreT, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring
  · rw [scoreT]; exact Finset.sum_nonneg fun i _ => by simp; nlinarith [mul_self_nonneg (x i).re, mul_self_nonneg (x i).im]
  · rw [dot, readZ, score_up, Matrix.map_mul, map_adj, wholes_is, wholes_is, show up (Pi.single r 1 : Fin n → GaussianInt) = Pi.single r 1 by funext a; by_cases h : a = r <;> simp [up, Pi.single_apply, h],
      ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, mulVec_single_one, mulVec_single_one]; rfl
  · let col : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] (Fin n → ℂ) := { toFun := fun M i => M i r, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have on : Function.Surjective col := fun v => ⟨of fun i _ => v i, rfl⟩
    rw [show (Set.range fun (w : Run n) i => mat1 w i r) = col '' Set.range (mat1 (n := n)) by rw [← Set.range_comp]; rfl, Submodule.span_image, span_runs, Submodule.map_top, LinearMap.range_eq_top.mpr on]
  · simp only [acrossKnockT, scoreT, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp; ring
  · have a : acrossKnockT e p = -(star e ⬝ᵥ p).im := by
      rw [acrossKnockT, dot, show (fun i => I * p i) = I • p from rfl, dotProduct_smul, smul_eq_mul]; simp
    rw [a, dot]; apply Complex.ext <;> simp
  · rw [dot, score_up, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

/-! ## 12. The older K5, on two rings -/

/-- the turn onto the next axis, the part on one side, and the three axes, as matrices -/
def relayM : Matrix (Fin 2) (Fin 2) ℂ := !![1, I; 1, -I]
def sideM (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ := if s then !![1, 0; 0, 0] else !![0, 0; 0, 1]
def axisM : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![1, 0; 0, -1], !![0, I; -I, 0], !![0, 1; 1, 0]]
/-- a family's number, against itself -/
def ray (F : Fam n) : Matrix (Fin n) (Fin n) ℂ := vecMulVec (num F) (star (num F))

/-- a share is told by the ray, and by its size not at all -/
theorem share_by_ray (L : ℕ) (S : Merged n) (P : Fam n) : oneShare L S P = ((L * (ray P).trace.re + (mat S * ray P).trace.re) / 2) / (L * (ray P).trace.re) := by
  have f : ∀ M : Matrix (Fin n) (Fin n) ℂ, (star (num P) ⬝ᵥ M *ᵥ num P).re = (M * ray P).trace.re := fun M => by
    rw [ray, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have t : (star (num P) ⬝ᵥ num P).re = (ray P).trace.re := by have := f 1; rwa [one_mulVec, Matrix.one_mul] at this
  rw [oneShare, scores_eq, scores_eq, mat_append, mat_append, mat_nothings, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, add_re, add_re, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← ofReal_natCast, re_ofReal_mul, f, t]
  congr 1; ring

omit [Movers] in
/-- what the three axes and the size read, out of the size, is all there is to a matrix of two rings that is its own adjoint -/
theorem three_and_the_size {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) (h : ∀ k, (axisM k * B).trace.re * A.trace.re = (axisM k * A).trace.re * B.trace.re) (a b : Fin 2) :
    B a b * (A.trace.re : ℂ) = (B.trace.re : ℂ) * A a b := by
  have part : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, Mᴴ = M → (M 0 0).im = 0 ∧ (M 1 1).im = 0 ∧ (M 1 0).re = (M 0 1).re ∧ (M 1 0).im = -(M 0 1).im := fun {M} hM => by
    have e := fun i j => congrFun (congrFun hM i) j
    have e0 := congrArg Complex.im (e 0 0); have e1 := congrArg Complex.im (e 1 1); have e2 := congrArg Complex.re (e 1 0); have e3 := congrArg Complex.im (e 1 0)
    simp only [conjTranspose_apply, star_def, conj_im, conj_re] at e0 e1 e2 e3
    exact ⟨by linarith, by linarith, e2.symm, e3.symm⟩
  obtain ⟨a1, a2, a3, a4⟩ := part hA; obtain ⟨b1, b2, b3, b4⟩ := part hB
  have read : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, (axisM 0 * M).trace.re = (M 0 0).re - (M 1 1).re ∧ (axisM 1 * M).trace.re = -(M 1 0).im + (M 0 1).im ∧ (axisM 2 * M).trace.re = (M 1 0).re + (M 0 1).re := fun {M} => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [trace_fin_two, mul_apply, mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] <;> simp [axisM] <;> try ring
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [read.1, read.1] at h0; rw [read.2.1, read.2.1, a4, b4] at h1; rw [read.2.2, read.2.2, a3, b3] at h2
  have tr : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.trace.re = (M 0 0).re + (M 1 1).re := fun M => by rw [trace_fin_two, add_re]
  rw [tr, tr] at h0 h1 h2 ⊢
  have out : ∀ (z w : ℂ) (s t : ℝ), z.re * s = t * w.re → z.im * s = t * w.im → z * (s : ℂ) = (t : ℂ) * w := fun z w s t x y => Complex.ext (by simpa using x) (by simpa using y)
  refine out _ _ _ _ ?_ ?_ <;> fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, a1, a2, a3, a4, b1, b2, b3, b4, zero_mul, mul_zero] <;> nlinarith [h0, h1, h2]

/-- **12. The older K5, on two rings.** The turn onto the next axis, what keeps the part on one side, the common knock, and the three questions, are runs merged -/
theorem r12_the_older_K5_on_two_rings :
    ∃ (relay : Merged 2) (side : Bool → Merged 2) (axis : Fin 3 → Run 2), relay.length = 2 ∧ (∀ s, (side s).length = 2) ∧
    (mat relay = relayM ∧ (∀ s, mat (side s) = (2 : ℂ) • sideM s) ∧ mat1 (knock 2) = I • 1) ∧
    (∀ (S : Merged 2) (P : Fam 2), ray (after S P) = mat S * ray P * (mat S)ᴴ) ∧
    ((∀ Z, (act 2 [relay] Z).trace = Z.trace) ∧ (∀ Z, (act 4 [side true, side false] Z).trace = Z.trace) ∧ (∀ Z, act 1 [[knock 2]] Z = Z) ∧ ∀ (N : ℕ) (E : Event 2), Positive (actMap N E)) ∧
    ((∀ k, mat1 (axis k) = axisM k) ∧
      (relayMᴴ * axisM 0 * relayM = (2 : ℂ) • axisM 1 ∧ relayMᴴ * axisM 1 * relayM = (2 : ℂ) • axisM 2 ∧ relayMᴴ * axisM 2 * relayM = (2 : ℂ) • axisM 0) ∧
      ∀ j k, j ≠ k → axisM j * axisM k = -(axisM k * axisM j)) ∧
    (∀ (P P' : Fam 2) (c : ℝ), 0 < c → ray P' = (c : ℂ) • ray P → ∀ L (S : Merged 2), oneShare L S P' = oneShare L S P) ∧
    ∀ P P' : Fam 2, num P ≠ 0 → num P' ≠ 0 →
      ((∀ k, oneShare 1 [axis k] P = oneShare 1 [axis k] P') ↔ ∀ L (S : Merged 2), oneShare L S P = oneShare L S P') := by
  obtain ⟨sw, hsw⟩ := every_move_is_a_run (n := 2) (Equiv.swap 0 1)
  have msw : mat1 sw = !![0, 1; 1, 0] := mat_ext_vec _ _ fun x => by
    rw [← vec_run, hsw]; ext i; fin_cases i <;> simp [vec, mulVec, dotProduct, Fin.sum_univ_two]
  have t0 : ∀ j : ℕ, mat1 (List.replicate j (.inl 0) : Run 2) = !![I ^ j, 0; 0, 1] := fun j => by rw [mat1_turns]; ext a b; fin_cases a <;> fin_cases b <;> simp [turnOne]
  have t1 : ∀ j : ℕ, mat1 (List.replicate j (.inl 1) : Run 2) = !![1, 0; 0, I ^ j] := fun j => by rw [mat1_turns]; ext a b; fin_cases a <;> fin_cases b <;> simp [turnOne]
  have i3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  let relay : Merged 2 := [List.replicate 3 (.inl 1), sw ++ List.replicate 1 (.inl 0)]
  let side : Bool → Merged 2 := fun s => [[], List.replicate 2 (.inl (if s then 1 else 0))]
  let axis : Fin 3 → Run 2 := ![List.replicate 2 (.inl 1), (sw ++ List.replicate 1 (.inl 0)) ++ List.replicate 3 (.inl 1), sw]
  have m1 : mat relay = relayM := by
    rw [show mat relay = mat1 (List.replicate 3 (.inl 1)) + mat1 (sw ++ List.replicate 1 (.inl 0)) by simp [mat, relay], mat1_append, t1, t0, msw, i3, relayM]
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have m2 : ∀ s, mat (side s) = (2 : ℂ) • sideM s := fun s => by
    rw [show mat (side s) = mat1 [] + mat1 (List.replicate 2 (.inl (if s then 1 else 0))) by simp [mat, side], mat1_nil]
    cases s
    · rw [if_neg (by simp), t0]; ext a b; fin_cases a <;> fin_cases b <;> simp [sideM] <;> norm_num
    · rw [if_pos rfl, t1]; ext a b; fin_cases a <;> fin_cases b <;> simp [sideM] <;> norm_num
  have m3 : ∀ k, mat1 (axis k) = axisM k := fun k => by
    fin_cases k
    · show mat1 (List.replicate 2 (.inl 1)) = _; rw [t1]; ext a b; fin_cases a <;> fin_cases b <;> simp [axisM]
    · show mat1 ((sw ++ List.replicate 1 (.inl 0)) ++ List.replicate 3 (.inl 1)) = _
      rw [mat1_append, mat1_append, t1, t0, msw, i3]; ext a b; fin_cases a <;> fin_cases b <;> simp [axisM]
    · show mat1 sw = _; rw [msw]; rfl
  have scale : ∀ (P P' : Fam 2) (c : ℝ), 0 < c → ray P' = (c : ℂ) • ray P → ∀ L (S : Merged 2), oneShare L S P' = oneShare L S P := fun P P' c hc h L S => by
    rw [share_by_ray, share_by_ray, h, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, re_ofReal_mul, re_ofReal_mul,
      show (L * (c * (ray P).trace.re) + c * (mat S * ray P).trace.re) / 2 = c * ((L * (ray P).trace.re + (mat S * ray P).trace.re) / 2) by ring, show (L : ℝ) * (c * (ray P).trace.re) = c * (L * (ray P).trace.re) by ring, mul_div_mul_left _ _ hc.ne']
  refine ⟨relay, side, axis, rfl, fun s => rfl, ⟨m1, m2, mat1_knock⟩, fun S P => ?_, ⟨fun Z => ?_, fun Z => ?_, fun Z => ?_, fun N E => (clauses5 2 N E).positive.2.1⟩, ⟨m3, ⟨?_, ?_, ?_⟩, ?_⟩, scale,
    fun P P' hP hP' => ⟨fun h => ?_, fun h k => h 1 _⟩⟩
  · rw [ray, num_after, star_mulVec, ← mul_vecMulVec, ← vecMulVec_mul, ← Matrix.mul_assoc]; rfl
  · simp only [act, sweep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, m1, relayM, trace_smul, trace_fin_two, mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    simp; ring_nf; try simp
  · simp only [act, sweep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, m2, sideM, trace_smul, trace_fin_two, mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply]
    simp; ring
  · simp only [act, sweep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mat_single, mat1_knock]
    rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; simp [smul_smul]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [relayM, axisM, mul_apply, Fin.sum_univ_two] <;> ring
  · ext a b; fin_cases a <;> fin_cases b <;> simp [relayM, axisM, mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring
  · ext a b; fin_cases a <;> fin_cases b <;> simp [relayM, axisM, mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp <;> ring
  · intro j k hjk
    fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | (ext a b; fin_cases a <;> fin_cases b <;> simp [axisM, mul_apply, Fin.sum_univ_two])
  · -- the three answers, and the size, are the ray
    have pos : ∀ F : Fam 2, num F ≠ 0 → 0 < (ray F).trace.re := fun F hF => by
      have e : (ray F).trace.re = (star (num F) ⬝ᵥ num F).re := by rw [ray, trace_vecMulVec, dotProduct_comm]
      rw [e]; refine lt_of_le_of_ne (by rw [size_nonneg]; exact Finset.sum_nonneg fun _ _ => normSq_nonneg _) fun h0 => hF ((size_zero _).mp h0.symm)
    have p := pos P hP; have p' := pos P' hP'
    have ax : ∀ k, (axisM k * ray P').trace.re * (ray P).trace.re = (axisM k * ray P).trace.re * (ray P').trace.re := fun k => by
      have := h k; rw [share_by_ray, share_by_ray, mat_single, m3] at this
      field_simp at this; push_cast at this; linarith
    refine fun L S => (scale P P' ((ray P').trace.re / (ray P).trace.re) (div_pos p' p) ?_ L S).symm
    have hr : ∀ F : Fam 2, (ray F)ᴴ = ray F := fun F => by rw [ray, conjTranspose_vecMulVec, star_star]
    have e := three_and_the_size (hr P) (hr P') ax
    ext1 a b
    have pc : ((ray P).trace.re : ℂ) ≠ 0 := by exact_mod_cast p.ne'
    rw [Matrix.smul_apply, smul_eq_mul, ofReal_div, div_mul_eq_mul_div, eq_div_iff pc, e]

/-! ## 13 and 14. The older far end -/

/-- the effects that runs generate: made of what runs do, self-adjoint, and read from nought to one -/
abbrev RunEf (n : ℕ) : Type := {E : Matrix (Fin n) (Fin n) ℂ // E ∈ Algebra.adjoin ℝ (Set.range (mat1 (n := n))) ∧ Eᴴ = E ∧ ∀ y : Fin n → ℂ, 0 ≤ (star y ⬝ᵥ E *ᵥ y).re ∧ (star y ⬝ᵥ E *ᵥ y).re ≤ (star y ⬝ᵥ y).re}
abbrev RunMs (n : ℕ) : Type := Σ k : ℕ, {E : Fin k → RunEf n // ∑ i, (E i).1 = 1}

/-- **the older far end's fragment,** with its effects made of what runs do: states are numbers of size one -/
noncomputable def runFragment (n : ℕ) : Target.Fragment where
  St := {x : Fin n → ℂ // (star x ⬝ᵥ x).re = 1}
  Ef := RunEf n
  Ms := RunMs n
  Out m := Fin m.1
  outFin _ := inferInstance
  effectOf m o := m.2.1 o
  weight s x := (star s.1 ⬝ᵥ x.1 *ᵥ s.1).re

theorem runs_make_every_matrix (n : ℕ) : Algebra.adjoin ℝ (Set.range (mat1 (n := n))) = ⊤ := (clauses3 n).generated

theorem run_effects (E : Matrix (Fin n) (Fin n) ℂ) : (∃ x : RunEf n, x.1 = E) ↔ Target.PosContraction E := by
  have sub : ∀ y : Fin n → ℂ, (star y ⬝ᵥ (1 - E) *ᵥ y).re = (star y ⬝ᵥ y).re - (star y ⬝ᵥ E *ᵥ y).re := fun y => by rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_re]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(pos_is _).mpr (form_tells _ x.2.2.1 fun P => (x.2.2.2 _).1), (pos_is _).mpr (form_tells _ (by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, x.2.2.1]) fun P => by
      have := (x.2.2.2 (num P)).2; rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_re]; linarith)⟩
  · rintro ⟨a, b⟩
    rw [pos_is] at a b
    exact ⟨⟨E, by rw [runs_make_every_matrix]; exact Algebra.mem_top, a.1, fun y => ⟨(Complex.le_def.mp (a.dotProduct_mulVec_nonneg y)).1, by have := (Complex.le_def.mp (b.dotProduct_mulVec_nonneg y)).1; rw [sub] at this; simp at this; linarith⟩⟩, rfl⟩

noncomputable def runSound (n : ℕ) : Target.SoundRep (runFragment n) where
  n := n
  ρ s := vecMulVec s.1 (star s.1)
  e x := x.1
  effects_pos x := (run_effects _).1 ⟨x, rfl⟩
  states_density s := ⟨(pos_is _).mpr (posSemidef_vecMulVec_self_star _), by
    rw [tr_is, trace_vecMulVec, dotProduct_comm]
    apply Complex.ext
    · exact s.2
    · have := (Complex.le_def.mp ((PosSemidef.one (n := Fin n) (R := ℂ)).dotProduct_mulVec_nonneg s.1)).2
      rw [one_mulVec] at this; exact this.symm⟩
  meas_sum m := m.2.2
  weight_trace s x := by
    show (star s.1 ⬝ᵥ x.1 *ᵥ s.1).re = _
    rw [show Target.tr (vecMulVec s.1 (star s.1) * x.1) = star s.1 ⬝ᵥ x.1 *ᵥ s.1 by rw [tr_is, vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]]

/-- **13. The far end on the rings.** What runs generate is every complex map. The fragment made of them has the far end's sound form, its effects are exactly the positive contractions,
and every family of them that sums to the unit is one of its measurements -/
theorem r13_the_far_end (n : ℕ) :
    Algebra.adjoin ℝ (Set.range (mat1 (n := n))) = ⊤ ∧ Target.SoundTarget (runFragment n) ∧
      (∀ E : Matrix (Fin n) (Fin n) ℂ, (∃ x : RunEf n, x.1 = E) ↔ Target.PosContraction E) ∧
      (∀ (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, Target.PosContraction (Es i)) → ∑ i, Es i = 1 →
        ∃ (m : RunMs n) (σ : Fin m.1 ≃ Fin k), ∀ o, (m.2.1 o).1 = Es (σ o)) := by
  refine ⟨runs_make_every_matrix n, ⟨runSound n⟩, run_effects, fun k Es h1 h2 => ?_⟩
  choose x hx using fun i => (run_effects (Es i)).2 (h1 i)
  exact ⟨⟨k, x, by rw [← h2]; exact Finset.sum_congr rfl fun i _ => hx i⟩, Equiv.refl _, hx⟩

/-- its processes: runs, each acting on a state's number by its matrix -/
noncomputable def runsAct (n : ℕ) : Target.Processes (runFragment n) where
  Pr := Run n
  act u s := ⟨mat1 u *ᵥ s.1, by rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, mat1_unitary, vecMul_one]; exact s.2⟩

/-- **14. The fragment, with runs for its processes,** meets items (i) to (iv) and (vi) -/
theorem r14_the_fragment_with_its_runs (n : ℕ) : ∃ R : Target.SoundRep (runFragment n), Target.ProcessRep R (runsAct n) := by
  refine ⟨runSound n, fun u => ⟨1, fun _ => mat1 (n := n) u, ?_, fun s => ?_⟩⟩
  · simp only [Fin.sum_univ_one]; exact mat1_unitary (n := n) u
  · simp only [Fin.sum_univ_one]
    show vecMulVec (mat1 u *ᵥ s.1) (star (mat1 u *ᵥ s.1)) = mat1 u * vecMulVec s.1 (star s.1) * (mat1 u)ᴴ
    rw [star_mulVec, ← mul_vecMulVec, ← vecMulVec_mul, Matrix.mul_assoc]

end Minimal.Stages

#print axioms Minimal.Stages.r02_a_familys_number_is_its_members_sum
#print axioms Minimal.Stages.r03_one_number_one_form
#print axioms Minimal.Stages.r01_one_drawing_one_form
#print axioms Minimal.Stages.r04_the_places_are_the_grid
#print axioms Minimal.Stages.r05_the_fields_end
#print axioms Minimal.Stages.r06_the_circles_end
#print axioms Minimal.Stages.r07_the_exchange_is_the_heading_turn_and_two_crossings
#print axioms Minimal.Stages.r08_own_lines_and_heading_turns_generate_every_complex_map
#print axioms Minimal.Stages.r09_K2_on_numbers
#print axioms Minimal.Stages.r10_K2_read_on_the_two_sides
#print axioms Minimal.Stages.r11_K1_on_tallies
#print axioms Minimal.Stages.r12_the_older_K5_on_two_rings
#print axioms Minimal.Stages.r13_the_far_end
#print axioms Minimal.Stages.r14_the_fragment_with_its_runs
