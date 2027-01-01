/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import QuestionsAndStates

/-!
# Two successive answers whose frequency no finite list determines exactly

`a_second_answer` in `QuestionsAndStates.lean` obtains a pair of answers from one question. A course can also contain two
questions, one after the other. This file gives an example in which no finite list of courses determines the joint
relative frequency of two such answers exactly.

The example is `asked_twice`: two ways, one at each strip; a question at the first strip; a half-silvered mirror; and
the same question again. By the squares both answers are yes with frequency one fourth. For every finite list of courses
and every distance there is an occupant of the foundation that performs the list and `asked_twice`, and whose frequency
differs from one fourth by less than this distance and is not equal to it (`no_finite_list_fixes_it`).

**Construction.** Each page has a vector of amplitudes, and the vectors of two pages need not be orthogonal. `bent` adds
to the squared norm of a page a small multiple of its inner products with the other pages, weighted by the difference
in the number of yes answers. These terms cancel in the sum over all pages. They do not change when more is done or
asked later, and they vanish for a page whose amplitudes are zero. The conditions of `Shares` are therefore satisfied,
and by `with_these_shares` there is an occupant with these frequencies.

The theorem excludes that a finite list forces the exact value. It does not exclude an occupant that has the exact
value, and `AsNearAsYouLike.lean` shows that the difference can be made arbitrarily small by the choice of the list.
-/

set_option autoImplicit false

open Matrix Complex Filter Topology

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several ids asks)
open Classical

variable {n : ℕ}

/-! ## An occupant with given frequencies of its pages -/

/-- Among the times at which the occupant performs `p`, the fraction with a page that has the property `Q` tends to
`r`. -/
def PageIs (O : Occupant) (p : Course n) (Q : Finset ℕ → Prop) (r : ℝ) : Prop :=
  Tendsto (fun T : ℕ => (moments O.step O.start (fun x => decide (O.Does p x ∧ Q (O.page x))) T : ℝ) /
    moments O.step O.start (fun x => decide (O.Does p x)) T) atTop (𝓝 r)

section
variable {ι : Type} [Fintype ι] [Nonempty ι] (E : ι → (Σ n, Course n) × Finset ℕ)

theorem page_is_round (p : Course n) (Q : Finset ℕ → Prop) (a : (goes_round_all E).Again p) : PageIs (goes_round_all E) p Q
    (((Finset.univ.filter fun j => Is E p j ∧ Q (E j).2).card : ℝ) / (Finset.univ.filter fun j => Is E p j).card) := by
  have L0 : 0 < Fintype.card ι := Fintype.card_pos
  have e : at_time (goes_round_all E).step (goes_round_all E).start (0 + Fintype.card ι) = at_time (goes_round_all E).step (goes_round_all E).start 0 := by
    rw [at_time_round, at_time_round]; exact Fin.ext (by simp)
  have t1 := steady _ _ (fun x => decide ((goes_round_all E).Does p x ∧ Q ((goes_round_all E).page x))) L0 e
  have t2 := steady _ _ (fun x => decide ((goes_round_all E).Does p x)) L0 e
  have z : ∀ P : (goes_round_all E).X → Bool, moments (goes_round_all E).step (goes_round_all E).start P 0 = 0 := fun P => by simp [moments]
  rw [z, Nat.sub_zero, zero_add, count_round E _ (fun j => Is E p j ∧ Q (E j).2)
    (fun j => by rw [decide_eq_true_iff, does_round, page_round])] at t1
  rw [z, Nat.sub_zero, zero_add, count_round E _ (fun j => Is E p j) (fun j => by rw [decide_eq_true_iff, does_round])] at t2
  have c0 : ((Finset.univ.filter fun j => Is E p j).card : ℝ) ≠ 0 := by
    obtain ⟨j, hj⟩ := (again_round E p).1 a
    have : 0 < (Finset.univ.filter fun j => Is E p j).card := Finset.card_pos.2 ⟨j, by simp [hj]⟩
    exact_mod_cast this.ne'
  have L1 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast L0.ne'
  have t := t1.div t2 (div_ne_zero c0 L1)
  rw [div_div_div_cancel_right₀ L1] at t
  have lim : ∀ {a b : ℝ} {g : ℕ → ℝ}, Tendsto g atTop (𝓝 a) → a = b → Tendsto g atTop (𝓝 b) := fun h e => e ▸ h
  unfold PageIs
  refine Tendsto.congr' ?_ (lim t (by congr!))
  filter_upwards [eventually_gt_atTop 0] with T hT
  have T0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  convert div_div_div_cancel_right₀ T0 _ _
  rfl
end

/-- Conditions under which numbers can be the relative frequencies of the pages of the courses in a list. -/
structure Shares (J : ∀ {n : ℕ}, Act n → Finset ℕ → ℝ) (L : List (Σ n, Course n)) : Prop where
  same : ∀ {n : ℕ} {p q : Act n}, SameDrawing p q → ∀ Y, J p Y = J q Y
  later : ∀ {n m : ℕ} {b : Course n} {q : Course m}, Later b q → Proper q → Left b → ∀ R : Finset ℕ → Prop,
    ∑ Y ∈ (ids (act q)).powerset, (if R (Y ∩ ids (act b)) then J (act q) Y else 0) = ∑ Y ∈ (ids (act b)).powerset, if R (Y ∩ ids (act b)) then J (act b) Y else 0
  sum : ∀ p ∈ L, ∑ Y ∈ (ids (act p.2)).powerset, J (act p.2) Y = 1
  parts : ∀ p ∈ L, ∃ (D : ℕ) (w : Finset ℕ → ℕ), 0 < D ∧ ∀ Y ∈ (ids (act p.2)).powerset, J (act p.2) Y = w Y / D
  left : ∀ p ∈ L, ∀ Y ∈ (ids (act p.2)).powerset, J (act p.2) Y ≠ 0 → amount (draw (act p.2)) Y ≠ 0

/-- **There is an occupant of the foundation with these frequencies.** -/
theorem with_these_shares {J : ∀ {n : ℕ}, Act n → Finset ℕ → ℝ} {L : List (Σ n, Course n)} (S : Shares J L) (ne : L ≠ []) :
    ∃ O : Occupant, AsWritten O ∧ (∀ p ∈ L, O.Again p.2) ∧ ∀ p ∈ L, ∀ Q : Finset ℕ → Prop,
      PageIs O p.2 Q (∑ Y ∈ (ids (act p.2)).powerset, if Q Y then J (act p.2) Y else 0) := by
  have mem : ∀ a : Fin L.length, L.get a ∈ L := L.get_mem
  choose D w D0 hw using fun a : Fin L.length => S.parts _ (mem a)
  let U : ℕ := (∏ a, D a) * ∏ a, kin L (L.get a)
  let t : Fin L.length → ℕ := fun a => U / (D a * kin L (L.get a))
  have U0 : 0 < U := Nat.mul_pos (Finset.prod_pos fun a _ => D0 a) (Finset.prod_pos fun a _ => kin_pos a)
  have t_is : ∀ a, (t a : ℝ) = U / (D a * kin L (L.get a)) := fun a => by
    have dv : D a * kin L (L.get a) ∣ U := Nat.mul_dvd_mul (Finset.dvd_prod_of_mem D (Finset.mem_univ a)) (Finset.dvd_prod_of_mem (fun a => kin L (L.get a)) (Finset.mem_univ a))
    have nz : ((D a * kin L (L.get a) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (D0 a) (kin_pos a)).ne'
    show ((U / (D a * kin L (L.get a)) : ℕ) : ℝ) = _
    rw [Nat.cast_div dv nz, Nat.cast_mul (D a)]
  let ι : Type := Σ a : Fin L.length, Σ Y : (ids (act (L.get a).2)).powerset, Fin (t a * w a Y)
  let E : ι → (Σ n, Course n) × Finset ℕ := fun s => (L.get s.1, s.2.1)
  have t0 : ∀ a, 0 < t a := fun a => by
    have : (t a : ℝ) ≠ 0 := by
      rw [t_is]
      exact div_ne_zero (by exact_mod_cast U0.ne') (mul_ne_zero (by exact_mod_cast (D0 a).ne') (by exact_mod_cast (kin_pos a).ne'))
    exact Nat.pos_of_ne_zero (by exact_mod_cast this)
  have some : ∀ a : Fin L.length, ∃ Y : (ids (act (L.get a).2)).powerset, 0 < t a * w a Y := by
    intro a
    by_contra no
    push Not at no
    have := S.sum _ (mem a)
    rw [Finset.sum_eq_zero] at this
    · exact zero_ne_one this
    · intro Y hY
      have := (Nat.mul_eq_zero.1 (Nat.le_zero.1 (no ⟨Y, hY⟩))).resolve_left (t0 a).ne'
      rw [hw a Y hY, this]; simp
  have : Nonempty ι := by
    obtain ⟨Y, hY⟩ := some ⟨0, List.length_pos_of_ne_nil ne⟩
    exact ⟨⟨_, Y, ⟨0, hY⟩⟩⟩
  have from_L : ∀ {n : ℕ} (p : Course n) (s : ι), Is E p s → ∃ (a : Fin L.length) (q : Course n), L.get a = ⟨n, q⟩ ∧ SameDrawing (act q) (act p) ∧ a = s.1 :=
    fun p s ⟨q, e, k⟩ => ⟨s.1, q, e, k, rfl⟩
  have put : ∀ {n : ℕ} (w : Σ n, Course n) (q : Course n), w = ⟨n, q⟩ → ∀ (P : ∀ {n : ℕ}, Course n → Prop), P w.2 → P q := by
    rintro n _ q rfl P h; exact h
  have count : ∀ {n : ℕ} (p : Course n) (Q : Finset ℕ → Prop), (∃ a : Fin L.length, Alike (L.get a) ⟨n, p⟩) →
      ((Finset.univ.filter fun s : ι => Is E p s ∧ Q (E s).2).card : ℝ) = U * ∑ Y ∈ (ids (act p)).powerset, if Q Y then J (act p) Y else 0 := by
    intro n p Q so
    have K0 : (kin L ⟨n, p⟩ : ℝ) ≠ 0 := by
      obtain ⟨a, ha⟩ := so
      have : 0 < kin L ⟨n, p⟩ := Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
      exact_mod_cast this.ne'
    rw [Finset.card_filter, Fintype.sum_sigma, Nat.cast_sum]
    have each : ∀ a : Fin L.length, ((∑ s : (Σ Y : (ids (act (L.get a).2)).powerset, Fin (t a * w a Y)),
        if Is E p ⟨a, s⟩ ∧ Q (E ⟨a, s⟩).2 then 1 else 0 : ℕ) : ℝ)
        = if Alike (L.get a) ⟨n, p⟩ then U * (∑ Y ∈ (ids (act p)).powerset, if Q Y then J (act p) Y else 0) / kin L ⟨n, p⟩ else 0 := by
      intro a
      rw [Fintype.sum_sigma, Nat.cast_sum]
      by_cases k : Alike (L.get a) ⟨n, p⟩
      · have k' : ∀ s, Is E p ⟨a, s⟩ := fun s => k
        have one : ∀ Y : (ids (act (L.get a).2)).powerset, ((∑ j : Fin (t a * w a Y), if Is E p ⟨a, Y, j⟩ ∧ Q (E ⟨a, Y, j⟩).2 then 1 else 0 : ℕ) : ℝ)
            = t a * D a * if Q Y.1 then J (act (L.get a).2) Y else 0 := fun Y => by
          have d0 : (D a : ℝ) ≠ 0 := by exact_mod_cast (D0 a).ne'
          by_cases z : Q Y.1
          · rw [if_pos z, hw a Y Y.2, Finset.sum_congr rfl fun j _ => if_pos ⟨k' ⟨Y, j⟩, z⟩]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.cast_mul]
            field_simp
          · rw [if_neg z]; simp [E, z]
        rw [if_pos k, Finset.sum_congr rfl fun Y _ => one Y, ← Finset.mul_sum,
          Finset.sum_coe_sort (ids (act (L.get a).2)).powerset fun Y => if Q Y then J (act (L.get a).2) Y else 0]
        have j : ∑ Y ∈ (ids (act (L.get a).2)).powerset, (if Q Y then J (act (L.get a).2) Y else 0) = ∑ Y ∈ (ids (act p)).powerset, if Q Y then J (act p) Y else 0 := by
          obtain ⟨q, e, s⟩ := k
          have pt : ∀ w : Σ n, Course n, w = ⟨n, q⟩ → ∑ Y ∈ (ids (act w.2)).powerset, (if Q Y then J (act w.2) Y else 0) = ∑ Y ∈ (ids (act q)).powerset, if Q Y then J (act q) Y else 0 := by rintro _ rfl; rfl
          rw [pt _ e, s.1]; exact Finset.sum_congr rfl fun Y _ => by rw [S.same s]
        have d0 : (D a : ℝ) ≠ 0 := by exact_mod_cast (D0 a).ne'
        rw [t_is, kin_same k, j]
        field_simp
      · have k' : ∀ s, ¬ Is E p ⟨a, s⟩ := fun s => k
        rw [if_neg k]; simp [k']
    rw [Finset.sum_congr rfl fun a _ => each a, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    show (kin L ⟨n, p⟩ : ℝ) * _ = _
    field_simp
  let O := goes_round_all E
  have : Finite O.X := O.finite
  have fin : Fintype O.X := Fintype.ofFinite O.X
  have again : ∀ a : Fin L.length, O.Again (L.get a).2 := fun a => by
    obtain ⟨Y, hY⟩ := some a
    exact (again_round _ _).2 ⟨⟨a, Y, ⟨0, hY⟩⟩, (L.get a).2, rfl, rfl, .refl _⟩
  -- the page has a nonzero amount
  have stands : ∀ {n : ℕ} (p : Course n) x, O.Does p x → amount (draw (act p)) (O.page x) ≠ 0 := by
    intro n p x d
    obtain ⟨s, rfl⟩ := (Fintype.equivFin ι).surjective x
    rw [does_round] at d
    obtain ⟨q, e, k⟩ := d
    rw [page_round, ← amount_calc k.2]
    have pos := Nat.pos_of_mul_pos_left s.2.2.pos
    have j0 : J (act (L.get s.1).2) s.2.1 ≠ 0 := by
      rw [hw s.1 _ s.2.1.2]
      exact div_ne_zero (by exact_mod_cast pos.ne') (by exact_mod_cast (D0 s.1).ne')
    have a0 := S.left _ (mem s.1) _ s.2.1.2 j0
    have pt : ∀ (w : Σ n, Course n) (Y : Finset ℕ), w = ⟨n, q⟩ → amount (draw (act w.2)) Y ≠ 0 → amount (draw (act q)) Y ≠ 0 := by
      rintro _ Y rfl h; exact h
    exact pt _ _ e a0
  have live : ∀ {n : ℕ} (p : Course n) x, O.Does p x → Left p := fun p x h => something_is_left (stands p x h)
  have every : ∀ x T, ∃ s, T ≤ s ∧ at_time O.step O.start s = x := by
    intro (x : Fin (Fintype.card ι)) T
    refine ⟨x.val + Fintype.card ι * T, ?_, ?_⟩
    · nlinarith [Fintype.card_pos (α := ι)]
    · rw [at_time_round]
      exact Fin.ext (by
        show (x.val + Fintype.card ι * T) % Fintype.card ι = x.val
        rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt x.isLt)
  have P : NothingLeftOut O := by
    refine ⟨every, ?_⟩
    intro n m m' b q q' h h' p p' lb a a'
    have two : ∀ {k : ℕ} (u : Course k), Later b u → Proper u → O.Again u → ∀ Z : Finset ℕ,
        (Fintype.card {x : {x // O.Does u x} // O.page x.1 ∩ ids (act b) = Z} : ℝ) = U * ∑ Y ∈ (ids (act b)).powerset, if Y ∩ ids (act b) = Z then J (act b) Y else 0 := by
      intro k u hu pu au Z
      have s := (again_round _ _).1 au
      have c := count u (fun Y => Y ∩ ids (act b) = Z) (by obtain ⟨j, hj⟩ := s; exact ⟨j.1, hj⟩)
      rw [S.later hu pu lb fun Y => Y = Z] at c
      refine Eq.trans ?_ (c.trans (by congr!))
      congr 1
      rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => O.Does u x) (fun x => O.page x ∩ ids (act b) = Z)), ← Fintype.card_subtype]
      refine Fintype.card_congr ((Fintype.equivFin ι).subtypeEquiv fun j => ?_).symm
      show _ ↔ (goes_round_all E).Does u _ ∧ (goes_round_all E).page _ ∩ _ = Z
      rw [does_round, page_round]
    have eq : ∀ Z : Finset ℕ, Fintype.card {x : {x // O.Does q x} // O.page x.1 ∩ ids (act b) = Z}
        = Fintype.card {x : {x // O.Does q' x} // O.page x.1 ∩ ids (act b) = Z} := fun Z => by
      exact_mod_cast (two q h p a Z).trans (two q' h' p' a' Z).symm
    let F : {x // O.Does q x} → Finset ℕ := fun x => O.page x.1 ∩ ids (act b)
    let F' : {x // O.Does q' x} → Finset ℕ := fun x => O.page x.1 ∩ ids (act b)
    let e : {x // O.Does q x} ≃ {x // O.Does q' x} :=
      (Equiv.sigmaFiberEquiv F).symm.trans ((Equiv.sigmaCongrRight fun Z => Fintype.equivOfCardEq (eq Z)).trans (Equiv.sigmaFiberEquiv F'))
    have keeps : ∀ x, F' (e x) = F x := fun x => ((Fintype.equivOfCardEq (eq (F x))) ⟨x, rfl⟩).2
    refine ⟨e, fun x i hi => ?_⟩
    have := congrArg (fun Z => i ∈ Z) (keeps x)
    simp only [F, F', Finset.mem_inter, hi, and_true, eq_iff_iff] at this
    exact this
  refine ⟨O, ⟨fun p x _ h => a_way_there (stands p x h), every, fun {n} b => ?_⟩, fun p hp => by obtain ⟨a, rfl⟩ := List.get_of_mem hp; exact again a, fun p hp Q => ?_⟩
  · by_cases l : Left b
    · exact (every_pair_of_nothing_left_out P).pairs b l
    have no : ∀ x, ¬ Begins O b x := fun x ⟨m, q, h, p, _, dx⟩ => l ((left_later h p).1 (live q x dx))
    exact ⟨PEmpty, PUnit, inferInstance, inferInstance,
      { toFun := fun x => absurd x.2 (no _), invFun := fun y => y.1.elim, left_inv := fun x => absurd x.2 (no _), right_inv := fun y => y.1.elim },
      fun r => r.elim, fun x => absurd x.2 (no _), fun q _ _ => ⟨fun _ => True, fun x => absurd x.2 (no _)⟩⟩
  · obtain ⟨a, rfl⟩ := List.get_of_mem hp
    have h := page_is_round E (L.get a).2 Q (again a)
    have c1 := count (L.get a).2 Q ⟨a, Alike.refl _⟩
    have c2 := count (L.get a).2 (fun _ => True) ⟨a, Alike.refl _⟩
    simp only [and_true, if_true] at c2
    rw [S.sum _ (mem a), mul_one] at c2
    rw [c1, c2, mul_div_cancel_left₀ _ (by exact_mod_cast U0.ne')] at h
    exact h

/-! ## The modified squares -/

/-- The real part of the inner product of two vectors of amplitudes. -/
noncomputable def meet (u v : Fin n → ℂ) : ℝ := (star u ⬝ᵥ v).re

theorem meet_symm (u v : Fin n → ℂ) : meet u v = meet v u := by
  simp only [meet, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Complex.mul_re]; ring
theorem meet_self (u : Fin n → ℂ) : meet u u = ∑ c, ‖u c‖ ^ 2 := by
  simp only [meet, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
theorem meet_done {S : CoherentSum n} {N : ℕ} (e : S.matrixᴴ * S.matrix = (N : ℂ) • 1) (u v : Fin n → ℂ) :
    meet (S.matrix *ᵥ u) (S.matrix *ᵥ v) = N * meet u v := by
  unfold meet
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, e, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  simp
theorem meet_zero (v : Fin n → ℂ) : meet 0 v = 0 := by simp [meet]

/-- The part of a vector at the strip `c`, and the part at the other strips. -/
def here (c : Fin n) (u : Fin n → ℂ) : Fin n → ℂ := fun d => if d = c then u c else 0
def away (c : Fin n) (u : Fin n → ℂ) : Fin n → ℂ := fun d => if d = c then 0 else u d
theorem here_away (c : Fin n) (u v : Fin n → ℂ) : meet (here c u) (away c v) = 0 ∧ meet (away c u) (here c v) = 0 ∧
    meet (here c u) (here c v) + meet (away c u) (away c v) = meet u v := by
  refine ⟨?_, ?_, ?_⟩
  · unfold meet; rw [dotProduct, Finset.sum_eq_zero, Complex.zero_re]; intro d _; by_cases h : d = c <;> simp [here, away, h]
  · unfold meet; rw [dotProduct, Finset.sum_eq_zero, Complex.zero_re]; intro d _; by_cases h : d = c <;> simp [here, away, h]
  · unfold meet; rw [← Complex.add_re, dotProduct, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun d _ => ?_; by_cases h : d = c
    · subst h; simp [here, away]
    · simp [here, away, h]

/-- `κ` times the squared norm of the page `Y`, plus the weighted inner products with the other pages. -/
noncomputable def bent (κ : ℕ) (p : Act n) (Y : Finset ℕ) : ℝ :=
  κ * meet (tally (draw p) Y) (tally (draw p) Y) + ∑ Z ∈ (ids p).powerset, ((Y.card : ℝ) - Z.card) * meet (tally (draw p) Y) (tally (draw p) Z)

theorem amount_meet (p : Act n) (Y : Finset ℕ) : amount (draw p) Y = meet (tally (draw p) Y) (tally (draw p) Y) := (meet_self _).symm

theorem bent_same (κ : ℕ) {p q : Act n} (h : SameDrawing p q) (Y : Finset ℕ) : bent κ p Y = bent κ q Y := by
  have t : ∀ Z, tally (draw p) Z = tally (draw q) Z := fun Z => funext fun c => tally_calc h.2 Z c
  simp only [bent, t, h.1]

theorem bent_all (κ : ℕ) (p : Act n) : ∑ Y ∈ (ids p).powerset, bent κ p Y = κ * total p := by
  have z : ∑ Y ∈ (ids p).powerset, ∑ Z ∈ (ids p).powerset, ((Y.card : ℝ) - Z.card) * meet (tally (draw p) Y) (tally (draw p) Z) = 0 := by
    have h := Finset.sum_comm (s := (ids p).powerset) (t := (ids p).powerset) (f := fun Y Z => ((Y.card : ℝ) - Z.card) * meet (tally (draw p) Y) (tally (draw p) Z))
    have h2 : ∑ Z ∈ (ids p).powerset, ∑ Y ∈ (ids p).powerset, ((Y.card : ℝ) - Z.card) * meet (tally (draw p) Y) (tally (draw p) Z)
        = - ∑ Y ∈ (ids p).powerset, ∑ Z ∈ (ids p).powerset, ((Y.card : ℝ) - Z.card) * meet (tally (draw p) Y) (tally (draw p) Z) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun Y _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun Z _ => ?_
      rw [meet_symm]; ring
    linarith
  simp only [bent, Finset.sum_add_distrib, z, add_zero, total, amount_meet, Finset.mul_sum]

/-- The frequencies that result. -/
noncomputable def bentShare (κ : ℕ) {n : ℕ} (p : Act n) (Y : Finset ℕ) : ℝ := bent κ p Y / (κ * total p)

theorem bent_ways (κ : ℕ) {S : CoherentSum n} (ne : S ≠ []) (free : S.NoLoss) (p : Act n) (Y : Finset ℕ) :
    bentShare κ (several p S) Y = bentShare κ p Y := by
  obtain ⟨N, pos, e⟩ := free
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have b : bent κ (several p S) Y = N * bent κ p Y := by
    simp only [bent, tally_several S ne, meet_done e, OneDrawing.ids_several S ne]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun Z _ => by ring
  have t : total (several p S) = N * total p := by
    simp only [total, amount_meet, tally_several S ne, meet_done e, OneDrawing.ids_several S ne, Finset.mul_sum]
  rw [bentShare, bentShare, b, t, mul_left_comm, mul_div_mul_left _ _ N0]

theorem bent_room (κ : ℕ) (p : Act n) (r : Fin (n + 1)) (Y : Finset ℕ) : bentShare κ (p.room r) Y = bentShare κ p Y := by
  have m : ∀ Y Z, meet (tally (draw (p.room r)) Y) (tally (draw (p.room r)) Z) = meet (tally (draw p) Y) (tally (draw p) Z) := fun Y Z => by
    obtain ⟨a, b⟩ := tally_room (draw p) r Y
    obtain ⟨a', b'⟩ := tally_room (draw p) r Z
    unfold meet
    simp only [dotProduct, draw, Fin.sum_univ_succAbove _ r, Pi.star_apply, a, a', b, b']
    simp
  rw [bentShare, bentShare, total_room]
  simp only [bent, m, ids]

theorem bent_ask (κ : ℕ) (p : Act n) {k : ℕ} (c : Fin n) (hk : k ∉ ids p) {Y : Finset ℕ} (hY : Y ∈ (ids p).powerset) :
    bentShare κ (p.ask k c) Y + bentShare κ (p.ask k c) (insert k Y) = bentShare κ p Y := by
  have t : ∀ Z ∈ (ids p).powerset, tally (draw (p.ask k c)) (insert k Z) = here c (tally (draw p) Z) ∧ tally (draw (p.ask k c)) Z = away c (tally (draw p) Z) := fun Z hZ => by
    have h := tally_ask k c (draw p) (fun w hw h => hk (yes_in p w hw h)) (no_mem hk hZ)
    exact ⟨funext fun d => (h d).1, funext fun d => (h d).2⟩
  have card : ∀ Z ∈ (ids p).powerset, ((insert k Z).card : ℝ) = Z.card + 1 := fun Z hZ => by
    rw [Finset.card_insert_of_notMem (no_mem hk hZ)]; push_cast; ring
  have e : bent κ (p.ask k c) Y + bent κ (p.ask k c) (insert k Y) = bent κ p Y := by
    simp only [bent, ids]
    rw [Finset.sum_powerset_insert hk, Finset.sum_powerset_insert hk, (t Y hY).1, (t Y hY).2]
    have s1 : ∑ Z ∈ (ids p).powerset, ((Y.card : ℝ) - (insert k Z).card) * meet (away c (tally (draw p) Y)) (tally (draw (p.ask k c)) (insert k Z)) = 0 :=
      Finset.sum_eq_zero fun Z hZ => by rw [(t Z hZ).1, (here_away c _ _).2.1, mul_zero]
    have s2 : ∑ Z ∈ (ids p).powerset, (((insert k Y).card : ℝ) - Z.card) * meet (here c (tally (draw p) Y)) (tally (draw (p.ask k c)) Z) = 0 :=
      Finset.sum_eq_zero fun Z hZ => by rw [(t Z hZ).2, (here_away c _ _).1, mul_zero]
    have s3 : ∑ Z ∈ (ids p).powerset, ((Y.card : ℝ) - Z.card) * meet (away c (tally (draw p) Y)) (tally (draw (p.ask k c)) Z)
        + ∑ Z ∈ (ids p).powerset, (((insert k Y).card : ℝ) - (insert k Z).card) * meet (here c (tally (draw p) Y)) (tally (draw (p.ask k c)) (insert k Z))
        = ∑ Z ∈ (ids p).powerset, ((Y.card : ℝ) - Z.card) * meet (tally (draw p) Y) (tally (draw p) Z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Z hZ => ?_
      rw [(t Z hZ).1, (t Z hZ).2, card Y hY, card Z hZ, ← (here_away c (tally (draw p) Y) (tally (draw p) Z)).2.2]; ring
    rw [s1, s2, ← s3, ← (here_away c (tally (draw p) Y) (tally (draw p) Y)).2.2]; ring
  rw [bentShare, bentShare, bentShare, total_ask p c hk, ← add_div, e]

/-- They do not change when more is done and asked later. -/
theorem bent_later (κ : ℕ) {m : ℕ} {b : Course n} {q : Course m} (h : Later b q) (R : Finset ℕ → Prop) : Proper q → ids (act b) ⊆ ids (act q) ∧
    ∑ Y ∈ (ids (act q)).powerset, (if R (Y ∩ ids (act b)) then bentShare κ (act q) Y else 0) = ∑ Y ∈ (ids (act b)).powerset, if R (Y ∩ ids (act b)) then bentShare κ (act b) Y else 0 := by
  induction h with
  | now => exact fun _ => ⟨Finset.Subset.refl _, rfl⟩
  | @ways m q S _ ih =>
    intro p
    obtain ⟨s, e⟩ := ih p.1
    refine ⟨by rw [ids_ways _ p.2.1]; exact s, Eq.trans ?_ e⟩
    rw [ids_ways _ p.2.1]
    exact Finset.sum_congr rfl fun Y _ => by rw [show act (q.ways S) = several (act q) S from rfl, bent_ways κ p.2.1 p.2.2]
  | @room m q r _ ih =>
    intro p
    obtain ⟨s, e⟩ := ih p
    refine ⟨s, Eq.trans ?_ e⟩
    exact Finset.sum_congr rfl fun Y _ => by rw [show act (q.room r) = (act q).room r from rfl, bent_room]
  | @ask m q k c _ ih =>
    intro p
    obtain ⟨s, e⟩ := ih p.1
    refine ⟨s.trans (Finset.subset_insert _ _), Eq.trans ?_ e⟩
    show ∑ Y ∈ (insert k (ids (act q))).powerset, _ = _
    rw [Finset.sum_powerset_insert p.2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y hY => ?_
    have : insert k Y ∩ ids (act b) = Y ∩ ids (act b) := Finset.insert_inter_of_notMem fun z => p.2 (s z)
    rw [this]
    by_cases z : R (Y ∩ ids (act b))
    · rw [if_pos z, if_pos z, if_pos z]; exact bent_ask κ (act q) c p.2 hY
    · rw [if_neg z, if_neg z, if_neg z, add_zero]

theorem meet_whole (p : Act n) (Y Z : Finset ℕ) : ∃ k : ℤ, meet (tally (draw p) Y) (tally (draw p) Z) = k := by
  have one : ∀ c, ∃ k : ℤ, (star (tally (draw p) Y c) * tally (draw p) Z c).re = k := fun c => by
    rw [tally_counts, tally_counts]
    generalize (((draw p).count ⟨Y, c, (true, true)⟩ : ℤ) - (draw p).count ⟨Y, c, (false, false)⟩) = a
    generalize (((draw p).count ⟨Y, c, (false, true)⟩ : ℤ) - (draw p).count ⟨Y, c, (true, false)⟩) = b
    generalize (((draw p).count ⟨Z, c, (true, true)⟩ : ℤ) - (draw p).count ⟨Z, c, (false, false)⟩) = a'
    generalize (((draw p).count ⟨Z, c, (false, true)⟩ : ℤ) - (draw p).count ⟨Z, c, (true, false)⟩) = b'
    exact ⟨(a - b) * (a' - b') + (a + b) * (a' + b'), by simp; ring⟩
  choose k hk using one
  exact ⟨∑ c, k c, by simp only [meet, dotProduct, Pi.star_apply, Complex.re_sum, hk, Int.cast_sum]⟩

/-- A bound for the sum of the added terms. -/
noncomputable def most (p : Act n) : ℕ := ⌈∑ Y ∈ (ids p).powerset, |∑ Z ∈ (ids p).powerset, ((Y.card : ℝ) - Z.card) * meet (tally (draw p) Y) (tally (draw p) Z)|⌉₊

theorem nothing_left {p : Act n} {Y : Finset ℕ} (h : amount (draw p) Y = 0) (κ : ℕ) : bent κ p Y = 0 := by
  have z : tally (draw p) Y = 0 := by
    funext c
    have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg ‖tally (draw p) Y c‖).1 h c (Finset.mem_univ c)
    simpa using this
  simp [bent, z, meet_zero]

theorem bent_natural {κ : ℕ} {p : Act n} (h : most p ≤ κ) {Y : Finset ℕ} (hY : Y ∈ (ids p).powerset) : ∃ w : ℕ, bent κ p Y = w := by
  by_cases a : amount (draw p) Y = 0
  · exact ⟨0, by rw [nothing_left a]; simp⟩
  have whole : ∃ k : ℤ, bent κ p Y = k := by
    choose k hk using fun Z => meet_whole p Y Z
    refine ⟨κ * k Y + ∑ Z ∈ (ids p).powerset, ((Y.card : ℤ) - Z.card) * k Z, ?_⟩
    simp only [bent, hk]; push_cast; rfl
  have pos : 0 ≤ bent κ p Y := by
    obtain ⟨m, hm⟩ := amount_nat (draw p) Y
    have m1 : (1 : ℝ) ≤ amount (draw p) Y := by
      rw [hm] at a ⊢; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast a)
    have b : |∑ Z ∈ (ids p).powerset, ((Y.card : ℝ) - Z.card) * meet (tally (draw p) Y) (tally (draw p) Z)| ≤ κ :=
      (Finset.single_le_sum (f := fun Y => |∑ Z ∈ (ids p).powerset, ((Y.card : ℝ) - Z.card) * meet (tally (draw p) Y) (tally (draw p) Z)|) (fun _ _ => abs_nonneg _) hY).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.2 h))
    have c := neg_abs_le (∑ Z ∈ (ids p).powerset, ((Y.card : ℝ) - Z.card) * meet (tally (draw p) Y) (tally (draw p) Z))
    have d : (κ : ℝ) ≤ κ * amount (draw p) Y := le_mul_of_one_le_right (Nat.cast_nonneg _) m1
    rw [bent, ← amount_meet]; linarith
  obtain ⟨k, hk⟩ := whole
  have : 0 ≤ k := by rw [hk] at pos; exact_mod_cast pos
  exact ⟨k.toNat, by rw [hk]; exact_mod_cast (Int.toNat_of_nonneg this).symm⟩

theorem bent_are_shares {L : List (Σ n, Course n)} (f : Fair L) {κ : ℕ} (κ0 : 0 < κ) (h : ∀ p ∈ L, most (act p.2) ≤ κ) : Shares (bentShare κ) L where
  same s Y := by rw [bentShare, bentShare, bent_same κ s, total_same s]
  later l p _ R := (bent_later κ l R p).2
  sum p hp := by
    have k : (κ : ℝ) ≠ 0 := by exact_mod_cast κ0.ne'
    simp only [bentShare]
    rw [← Finset.sum_div, bent_all, div_self (mul_ne_zero k (f p hp).2)]
  parts p hp := by
    choose w hw using fun Y : (ids (act p.2)).powerset => bent_natural (h p hp) Y.2
    refine ⟨κ * tot p, fun Y => if hY : Y ∈ (ids (act p.2)).powerset then w ⟨Y, hY⟩ else 0, Nat.mul_pos κ0 ?_, fun Y hY => ?_⟩
    · have : (tot p : ℝ) ≠ 0 := by rw [tot_is]; exact (f p hp).2
      exact Nat.pos_of_ne_zero (by exact_mod_cast this)
    · beta_reduce
      rw [bentShare, hw ⟨Y, hY⟩, dif_pos hY, Nat.cast_mul, tot_is]
  left p _ Y _ j a := j (by rw [bentShare, nothing_left a, zero_div])

/-! ## The example -/

/-- One way at each of two strips, the second a quarter turn ahead. -/
def twoWays : Moments 2 := ![[(true, true)], [(false, true)]]
def halfMirror : CoherentSum 2 := [[], [.swap 0 1, .step 0, .step 1]]

/-- A question at the first strip, a half-silvered mirror, and the same question again. -/
def asked_twice : Course 2 := (((Course.run twoWays).ask 0 0).ways halfMirror).ask 1 0

theorem halfMirror_free : halfMirror.NoLoss := by
  refine ⟨2, by norm_num, ?_⟩
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [halfMirror, CoherentSum.matrix, Paper50.matrix, Move.matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.one_apply, Equiv.swap_apply_def] <;>
    norm_num

theorem asked_twice_proper : Proper asked_twice := by
  refine ⟨⟨⟨trivial, by simp [act, ids]⟩, by simp [halfMirror], halfMirror_free⟩, ?_⟩
  show 1 ∉ ids (several (act ((Course.run twoWays).ask 0 0)) halfMirror)
  rw [OneDrawing.ids_several _ (by simp [halfMirror])]
  simp [act, ids]

theorem asked_twice_ids : ids (act asked_twice) = {1, 0} := by decide
theorem asked_twice_drawn : draw (act asked_twice) =
    [⟨{1, 0}, 0, (true, true)⟩, ⟨∅, 1, (false, true)⟩, ⟨{0}, 1, (false, true)⟩, ⟨{1}, 0, (false, false)⟩] := by decide

theorem asked_twice_counts : amount (draw (act asked_twice)) {1, 0} = 2 ∧ total (act asked_twice) = 8 ∧
    ∀ κ : ℕ, bent κ (act asked_twice) {1, 0} = 2 * κ - 2 := by
  have pw : ({1, 0} : Finset ℕ).powerset = {∅, {0}, {1}, {1, 0}} := by decide
  have n1 : ({1, 0} : Finset ℕ) ≠ ∅ := by decide
  have n2 : ({1, 0} : Finset ℕ) ≠ {0} := by decide
  have n3 : ({1, 0} : Finset ℕ) ≠ {1} := by decide
  have n4 : ({0} : Finset ℕ) ≠ {1} := by decide
  have n5 : (∅ : Finset ℕ) ≠ {0} := by decide
  have n6 : (∅ : Finset ℕ) ≠ {1} := by decide
  have t1 : tally (draw (act asked_twice)) {1, 0} = ![1 + I, 0] := by
    rw [asked_twice_drawn]; funext c; fin_cases c <;> simp [tally, n1.symm, n2.symm, n3.symm, z]
  have t2 : tally (draw (act asked_twice)) ∅ = ![0, -1 + I] := by
    rw [asked_twice_drawn]; funext c; fin_cases c <;> simp [tally, n1, n5.symm, n6.symm, z]
  have t3 : tally (draw (act asked_twice)) {0} = ![0, -1 + I] := by
    rw [asked_twice_drawn]; funext c; fin_cases c <;> simp [tally, n2, n5, n4.symm, z]
  have t4 : tally (draw (act asked_twice)) {1} = ![-1 - I, 0] := by
    rw [asked_twice_drawn]; funext c; fin_cases c <;> simp [tally, n3, n6, n4, z]; ring
  have m11 : meet (![1 + I, 0] : Fin 2 → ℂ) ![1 + I, 0] = 2 := by simp [meet, dotProduct, Fin.sum_univ_two]; norm_num
  have m22 : meet (![0, -1 + I] : Fin 2 → ℂ) ![0, -1 + I] = 2 := by simp [meet, dotProduct, Fin.sum_univ_two]; norm_num
  have m44 : meet (![-1 - I, 0] : Fin 2 → ℂ) ![-1 - I, 0] = 2 := by simp [meet, dotProduct, Fin.sum_univ_two]; norm_num
  have m14 : meet (![1 + I, 0] : Fin 2 → ℂ) ![-1 - I, 0] = -2 := by simp [meet, dotProduct, Fin.sum_univ_two]; norm_num
  have m12 : meet (![1 + I, 0] : Fin 2 → ℂ) ![0, -1 + I] = 0 := by simp [meet, dotProduct, Fin.sum_univ_two]
  have sums : ∀ g : Finset ℕ → ℝ, ∑ Z ∈ (ids (act asked_twice)).powerset, g Z = g ∅ + (g {0} + (g {1} + g {1, 0})) := fun g => by
    rw [asked_twice_ids, pw, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  refine ⟨by rw [amount_meet, t1, m11], ?_, fun κ => ?_⟩
  · rw [total, sums]; simp only [amount_meet, t1, t2, t3, t4, m11, m22, m44]; norm_num
  · rw [bent, sums, t1, t2, t3, t4, m11, m12, m14]
    have c2 : ({1, 0} : Finset ℕ).card = 2 := by decide
    simp [c2]; ring

theorem at_most_the_sum {α : Type*} (g : α → ℕ) (K : List α) : ∀ p ∈ K, g p ≤ (K.map g).sum := by
  induction K with
  | nil => intro p h; exact absurd h (by simp)
  | cons a K ih =>
    intro p h
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih p h).trans (Nat.le_add_left _ _)

theorem large_enough (K : List (Σ n, Course n)) (ε : ℝ) : ∃ κ : ℕ, 0 < κ ∧ (∀ p ∈ K, most (act p.2) ≤ κ) ∧ 1 / ε < κ := by
  have a := at_most_the_sum (fun p : Σ n, Course n => most (act p.2)) K
  have b := Nat.le_ceil (1 / ε)
  generalize (K.map fun p : Σ n, Course n => most (act p.2)).sum = u at a
  generalize ⌈1 / ε⌉₊ = v at b
  refine ⟨u + v + 1, Nat.succ_pos _, fun p hp => (a p hp).trans (by omega), ?_⟩
  have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  push_cast
  linarith

theorem share_of_both {κ : ℕ} (κ0 : 0 < κ) : ∑ Y ∈ (ids (act asked_twice)).powerset, (if Y = {1, 0} then bentShare κ (act asked_twice) Y else 0) = 1 / 4 - 1 / (4 * κ) := by
  obtain ⟨-, t, b⟩ := asked_twice_counts
  have mem : ({1, 0} : Finset ℕ) ∈ (ids (act asked_twice)).powerset := by rw [asked_twice_ids]; exact Finset.mem_powerset_self _
  have κr : (0 : ℝ) < κ := by exact_mod_cast κ0
  rw [Finset.sum_eq_single_of_mem _ mem fun Y _ h => if_neg h, if_pos rfl, bentShare, b, t]; field_simp; ring

/-- **No finite list determines the value exactly.** By the squares both answers of `asked_twice` are yes with
frequency one fourth. For every finite list and every distance there is an occupant of the foundation that performs
all of them, and for which the frequency is within this distance and is not one fourth. -/
theorem no_finite_list_fixes_it (L : List (Σ n, Course n)) (f : Fair L) (ε : ℝ) (ε0 : 0 < ε) : ∃ O : Occupant, AsWritten O ∧
    (∀ p ∈ L, O.Again p.2) ∧ O.Again asked_twice ∧
    amount (draw (act asked_twice)) {1, 0} / total (act asked_twice) = 1 / 4 ∧
    ∃ r : ℝ, PageIs O asked_twice (fun Y => Y = {1, 0}) r ∧ r ≠ 1 / 4 ∧ |r - 1 / 4| < ε := by
  have fK : Fair (⟨2, asked_twice⟩ :: L) := fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨asked_twice_proper, by show total _ ≠ 0; rw [asked_twice_counts.2.1]; norm_num⟩
    · exact f p hp
  obtain ⟨κ, κ0, big, k1⟩ := large_enough (⟨2, asked_twice⟩ :: L) ε
  obtain ⟨O, W, A, sh⟩ := with_these_shares (bent_are_shares fK κ0 big) (List.cons_ne_nil _ _)
  have h := sh _ List.mem_cons_self fun Y => Y = {1, 0}
  have κr : (0 : ℝ) < κ := by exact_mod_cast κ0
  have h' : PageIs O asked_twice (fun Y => Y = {1, 0}) (1 / 4 - 1 / (4 * κ)) := by
    have e := share_of_both κ0
    have lim : ∀ {a b : ℝ}, PageIs O asked_twice (fun Y => Y = {1, 0}) a → a = b → PageIs O asked_twice (fun Y => Y = {1, 0}) b := fun h e => e ▸ h
    exact lim h (Eq.trans (by congr!) e)
  refine ⟨O, W, fun p hp => A p (List.mem_cons_of_mem _ hp), A _ List.mem_cons_self, by rw [asked_twice_counts.1, asked_twice_counts.2.1]; norm_num, _, h', ?_, ?_⟩
  · have : 0 < 1 / (4 * (κ : ℝ)) := by positivity
    linarith
  · have : 1 / (4 * (κ : ℝ)) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ ε0] at k1
      nlinarith
    rw [show (1 : ℝ) / 4 - 1 / (4 * κ) - 1 / 4 = -(1 / (4 * κ)) by ring, abs_neg, abs_of_pos (by positivity)]
    exact this

end Paper50.InMarks

open Paper50.InMarks in
#print axioms with_these_shares
open Paper50.InMarks in
#print axioms no_finite_list_fixes_it
