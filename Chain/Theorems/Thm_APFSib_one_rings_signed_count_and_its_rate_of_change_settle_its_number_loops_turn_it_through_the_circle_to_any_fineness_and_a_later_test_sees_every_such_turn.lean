/-
name: APFSib_one_rings_signed_count_and_its_rate_of_change_settle_its_number_loops_turn_it_through_the_circle_to_any_fineness_and_a_later_test_sees_every_such_turn
title: One ring's signed count and its rate of change settle its number, loops turn it through the circle to any fineness, and a later test sees every such turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, K3 on the rebuilt occupant, Closet 20b1b7c8e, 22 December 2026, on the author's word to him of 10:54, "K2 is discharged. Let's roll on
 k3!"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. a_run_walked_back_is_the_same_object: on the rebuilt occupant, a run and then its walk back, either way about, gives the same object, with no
    record kept.
 2. the_first_jet_of_a_ring: the signed count now, and after one knock, settle a ring's number; the second is the first one's rate of change; no one
    number read linearly does.
 3. what_keeps_the_size_of_the_pair, the_circle_of_one_ring: what keeps the pair's size is a turn or a mirrored turn; the loops that keep a ring to
    itself turn it, in closure, through the whole circle. no_loop_makes_an_eighth_turn_exactly.
 4. one_ring_turned_against_the_others, a_later_test_sees_every_turn_of_one_ring: loops turn one ring against the others as near as wanted to every
    turn, and with two or more rings some later question sees each such turn but none.
 5. a_turn_carried_to_another_ring_keeps_its_way_round: a loop that takes one ring to another takes its turns to the same turns.
 6. the_moves_generate: single knocks and exchanges generate every complex matrix of the rings.
note: The circle is the closure, and not the loops' own turns. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Theorems.Thm_APFSib_the_common_knock_descends_to_the_readout_as_a_central_quarter_turn_every_closed_process_keeps_its_way_round_and_no_question_sees_a_common_turn
import Theorems.Thm_APFSib_to_any_fineness_the_loops_of_a_context_are_all_the_unitary_turns_of_its_rings_and_steps_as_small_as_wanted_join_them_to_doing_nothing
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake

set_option autoImplicit false

namespace APFSib.K3OnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun

variable {n : ℕ}

/-- **1. Go by a run and walk it back, either way about: it is the same object again, and no record was kept.** -/
theorem a_run_walked_back_is_the_same_object (m : Made) (e : NNReal) (C : ℕ → NNReal) (w : List (RMove n)) (x : StM m n) (hx : x.2 = ∅) :
    ∀ l ∈ [w ++ rwalkBack w, rwalkBack w ++ w], ∃ y : StM m n, Executes (stepM m) (after (holdsOf l) (Word.nil n)) x y ∧ y.2 = ∅ ∧
      drawn (after (holdsOf l) (Word.nil n)) = ∅ ∧ APFB01.physicalClass (CtM m e C n) y = APFB01.physicalClass (CtM m e C n) x := by
  intro l hl
  have h : ract l = 1 := by
    have u := ract_unitary w
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [ract_app, ract_back]; exact mul_eq_one_comm.1 u
    · rw [ract_app, ract_back]; exact u
  obtain ⟨z, h1, h2, h3⟩ := holds_run m (holdsOf l) x hx
  refine ⟨z, h3 _ z rfl, h1, by rw [after_draws]; rfl, what_reads_alike_is_one_object m e C z x h1 hx ?_⟩
  rw [h2]; apply phases_tell_all; rw [a_run_does_what_its_matrix_does, h, one_mulVec]

theorem signed_count_is_shown (r : Fin n) (P : List (Outs n)) : signedCount r P = shown (famNum P r) := by
  induction P with
  | nil => simp [signedCount, shown, famNum]
  | cons p P ih =>
      have one : signOf p r = shown (phases p r) := by
        unfold signOf shown phases
        cases h1 : p (r, false) <;> cases h2 : p (r, true) <;> simp [ph]
      rw [famNum_cons, Pi.add_apply]
      simp only [signedCount, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, one]; simp only [shown, Complex.add_re, Complex.add_im]; ring

theorem famNum_knocked (P : List (Outs n)) : famNum (P.map cknock) = Complex.I • famNum P := by
  induction P with
  | nil => simp [famNum]
  | cons p P ih => rw [List.map_cons, famNum_cons, famNum_cons, ih, common_knock_num, smul_add]

/-- **2. The first jet of a ring.** Its first number is the signed count now. Its second is the signed count after one
knock, and that is the first one's rate of change along the circle. The two settle the ring's number, whatever it is. No one
number does: whatever real number is read off linearly, something that is not nothing reads nought; and two single
outputs already agree now and differ after a knock. -/
theorem the_first_jet_of_a_ring (r : Fin n) :
    (∀ P : List (Outs n), signedCount r (P.map cknock) = shown (Complex.I * famNum P r) ∧
      HasDerivAt (fun t : ℝ => shown (Complex.exp (t * Complex.I) * famNum P r)) (signedCount r (P.map cknock)) 0 ∧
      shown (Complex.exp ((0 : ℝ) * Complex.I) * famNum P r) = signedCount r P) ∧
    (∀ P Q : List (Outs n), famNum P r = famNum Q r ↔
      signedCount r P = signedCount r Q ∧ signedCount r (P.map cknock) = signedCount r (Q.map cknock)) ∧
    (∀ f : ℂ →ₗ[ℝ] ℝ, ∃ x : ℂ, x ≠ 0 ∧ f x = 0) ∧
    ∃ p q : Outs n, signedCount r [p] = signedCount r [q] ∧ signedCount r ([p].map cknock) ≠ signedCount r ([q].map cknock) := by
  have k : ∀ P : List (Outs n), signedCount r (P.map cknock) = shown (Complex.I * famNum P r) := fun P => by
    rw [signed_count_is_shown, famNum_knocked]; rfl
  refine ⟨fun P => ⟨k P, ?_, ?_⟩, fun P Q => ?_, fun f => ?_, fun _ => false, fun x => x.2, ?_, ?_⟩
  · rw [k]
    set x := famNum P r
    have e : (fun t : ℝ => shown (Complex.exp (t * Complex.I) * x)) =
        fun t : ℝ => (Complex.exp (t * Complex.I) * x).re - (Complex.exp (t * Complex.I) * (-Complex.I * x)).re := by
      funext t; simp only [shown]; congr 1
      rw [show Complex.exp (t * Complex.I) * (-Complex.I * x) = -Complex.I * (Complex.exp (t * Complex.I) * x) by ring]
      simp
    rw [e]
    refine ((the_knock_is_the_rate_of_change x).sub (the_knock_is_the_rate_of_change (-Complex.I * x))).congr_deriv ?_
    simp [shown]
  · rw [signed_count_is_shown]; simp
  · rw [signed_count_is_shown, signed_count_is_shown, k, k]
    constructor
    · intro h; rw [h]; exact ⟨rfl, rfl⟩
    · rintro ⟨a, b⟩
      simp only [shown, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at a b
      apply Complex.ext <;> linarith
  · by_cases h : f Complex.I = 0 ∧ f 1 = 0
    · exact ⟨1, one_ne_zero, h.2⟩
    · refine ⟨((f Complex.I : ℝ) : ℂ) - (f 1 : ℝ) * Complex.I, fun z => h ?_, ?_⟩
      · have a := congrArg Complex.re z; have b := congrArg Complex.im z
        simp at a b; exact ⟨a, b⟩
      · have : ((f Complex.I : ℝ) : ℂ) - (f 1 : ℝ) * Complex.I = (f Complex.I) • (1 : ℂ) - (f 1) • Complex.I := by
          simp [Complex.real_smul]
        rw [this, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  · simp [signedCount, signOf]
  · simp [signedCount, signOf, cknock]; norm_num

/-- **3. All that keeps the size of the pair:** a turn, or a turn of the mirror. So the turns are all the ways to keep the
ring's ledger form and its way round, which is what `SO(2)` says. -/
theorem what_keeps_the_size_of_the_pair (A : ℂ →ₗ[ℝ] ℂ) (h : ∀ x, ‖A x‖ = ‖x‖) :
    (∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x, A x = u * x) ∨ ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x, A x = u * star x := by
  have lin : ∀ x : ℂ, A x = x.re * A 1 + x.im * A Complex.I := by
    intro x
    have : x = x.re • (1 : ℂ) + x.im • Complex.I := by simp [Complex.real_smul]
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  set u := A 1; set v := A Complex.I
  have hu : ‖u‖ = 1 := by rw [h]; simp
  have hv : ‖v‖ = 1 := by rw [h]; simp
  have huv : ‖u + v‖ ^ 2 = 2 := by
    rw [← map_add, h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have a : u.re * u.re + u.im * u.im = 1 := by rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu]; norm_num
  have b : v.re * v.re + v.im * v.im = 1 := by rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv]; norm_num
  have c : u.re * v.re + u.im * v.im = 0 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im] at huv; nlinarith
  have key : v = Complex.I * u ∨ v = -(Complex.I * u) := by
    set k : ℝ := u.re * v.im - u.im * v.re with hk
    have e : v = k * (Complex.I * u) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        linear_combination (-v.re) * a + u.re * c
      · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        linear_combination (-v.im) * a + u.im * c
    have kk : k * k = 1 := by
      have : k * k = (u.re * u.re + u.im * u.im) * (v.re * v.re + v.im * v.im) - (u.re * v.re + u.im * v.im) ^ 2 := by rw [hk]; ring
      rw [this, a, b, c]; norm_num
    rcases mul_self_eq_one_iff.1 kk with h1 | h1
    · left; rw [e, h1]; simp
    · right; rw [e, h1]; simp
  rcases key with k | k
  · exact Or.inl ⟨u, hu, fun x => by rw [lin, k]; apply Complex.ext <;> simp <;> ring⟩
  · exact Or.inr ⟨u, hu, fun x => by rw [lin, k]; apply Complex.ext <;> simp <;> ring⟩

theorem a_sector_turn_has_size_one (r : Fin n) (z : ℂ) (h : SectorTurn r z) : ‖z‖ = 1 := by
  obtain ⟨L, S, hS, e⟩ := h
  have k := (a_loop_keeps_the_ledger_form L S hS).2.2.2.1 (Pi.single r 1) (Pi.single r 1)
  rw [e] at k
  simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec, star_smul, smul_dotProduct, dotProduct_smul, dotProduct_single,
    Pi.star_apply, Pi.single_eq_same, star_one, smul_eq_mul, mul_one, Complex.one_re] at k
  have : Complex.normSq z = 1 := by rw [← k, Complex.normSq_apply]; simp
  rw [Complex.normSq_eq_norm_sq] at this
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]

/-- **4. One ring's circle.** The loops that keep a ring to itself turn its pair, to any fineness, by every turn and by
nothing else. The closure is the whole circle, and it is joined. -/
theorem the_circle_of_one_ring (r : Fin n) :
    closure {z | SectorTurn r z} = Metric.sphere (0 : ℂ) 1 ∧ IsPathConnected (closure {z | SectorTurn r z}) := by
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have e : closure {z | SectorTurn r z} = Metric.sphere (0 : ℂ) 1 := by
    apply Set.Subset.antisymm
    · refine closure_minimal (fun z hz => ?_) Metric.isClosed_sphere
      rw [mem_sphere_zero_iff_norm]; exact a_sector_turn_has_size_one r z hz
    · rw [← (the_common_turns_close_to_the_circle (n := n) hn).1]
      refine closure_mono fun z hz => ?_
      obtain ⟨L, S, h, hz⟩ := hz
      exact ⟨L, S, h, by rw [hz, smul_mulVec, one_mulVec]⟩
  exact ⟨e, by rw [e, ← (the_common_turns_close_to_the_circle (n := n) hn).1]; exact (the_common_turns_close_to_the_circle hn).2.2⟩

/-- **5. But no loop makes an eighth of a turn exactly.** What loops do has its entries in the Gaussian fractions, and the
eighth turn has none. So the circle is the closure, "to any fineness", and not the loops' own turns. -/
theorem no_loop_makes_an_eighth_turn_exactly (r : Fin n) :
    ‖((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)‖ = 1 ∧ ¬ SectorTurn r ((1 + Complex.I) / (Real.sqrt 2 : ℝ)) := by
  have s2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have ns : ‖((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)‖ = 1 := by
    have : Complex.normSq ((1 + Complex.I) / (Real.sqrt 2 : ℝ)) = 1 := by
      rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num), Complex.normSq_apply]; norm_num
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg ((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)]
  refine ⟨ns, ?_⟩
  rintro ⟨L, S, h, e⟩
  obtain ⟨M, hM⟩ := a_familys_number_is_gaussian S
  have ent : (turnOf L S *ᵥ Pi.single r 1) r = ((L : ℝ)⁻¹ : ℝ) • GaussianInt.toComplex (M r r) := by
    rw [turnOf, hM, mulVec_single_one]; rfl
  have k := congrArg Complex.re (congrFun e r)
  rw [ent] at k
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    Complex.real_smul, Complex.re_ofReal_mul, Complex.div_ofReal_re, Complex.add_re, Complex.one_re, Complex.I_re, add_zero] at k
  have l0 : (L : ℝ) ≠ 0 := by have := h.1; exact_mod_cast (show L ≠ 0 by omega)
  have key : Real.sqrt 2 * ((M r r).re : ℝ) = L := by
    have q : (GaussianInt.toComplex (M r r)).re = ((M r r).re : ℝ) := (GaussianInt.intCast_re _).symm
    rw [q] at k; field_simp at k; linarith
  have m0 : ((M r r).re : ℝ) ≠ 0 := by intro z; rw [z, mul_zero] at key; exact l0 key.symm
  refine irrational_sqrt_two ⟨(L : ℚ) / ((M r r).re : ℚ), ?_⟩
  push_cast; rw [← key]; field_simp

/-- **6. One ring is turned against the others by a loop,** as near as wanted to every turn. -/
theorem one_ring_turned_against_the_others (r : Fin n) :
    (∀ w : GaussianInt, w ≠ 0 → turnOne r (w.toComplex ^ 2 / (w.norm : ℂ)) ∈ LoopTurns n) ∧
      closure {z | turnOne r z ∈ LoopTurns n} = Metric.sphere (0 : ℂ) 1 := by
  have a : ∀ w : GaussianInt, w ≠ 0 → turnOne r (w.toComplex ^ 2 / (w.norm : ℂ)) ∈ LoopTurns n := by
    intro w hw
    have pos : 0 < w.norm := GaussianInt.norm_pos.2 hw
    have size : star (w.toComplex) * w.toComplex = (w.norm : ℂ) := by
      rw [show star w.toComplex = (star w).toComplex from (GaussianInt.toComplex_star w).symm, ← map_mul, mul_comm,
        ← Zsqrtd.norm_eq_mul_conj]; simp
    have cast : ((w.norm.toNat : ℕ) : ℝ) = (w.norm : ℝ) := by
      have : ((w.norm.toNat : ℕ) : ℤ) = w.norm := Int.toNat_of_nonneg pos.le
      exact_mod_cast this
    have n0 : (w.norm : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    refine (the_loops_turns_are_the_gaussian_unitaries _).2 ⟨?_, w.norm.toNat,
      diagonal fun s => if s = r then w ^ 2 else (w.norm : GaussianInt), by omega, ?_⟩
    · rw [turnOne, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext s
      simp only [Pi.star_apply]
      split_ifs
      · rw [star_div₀, star_pow, show star (w.norm : ℂ) = w.norm by simp]
        field_simp
        rw [← mul_pow, size]
      · simp
    · ext i j
      simp only [turnOne, Matrix.smul_apply, Matrix.map_apply, diagonal_apply, Complex.real_smul]
      by_cases hij : i = j
      · subst hij; simp only [if_true]
        rw [cast]; push_cast
        split_ifs
        · rw [map_pow]; field_simp
        · simp only [map_intCast]; field_simp
      · simp [hij]
  refine ⟨a, Set.Subset.antisymm ?_ ?_⟩
  · refine closure_minimal (fun z hz => ?_) Metric.isClosed_sphere
    rw [mem_sphere_zero_iff_norm]
    obtain ⟨L, S, h, e⟩ := hz
    refine a_sector_turn_has_size_one r z ⟨L, S, h, ?_⟩
    rw [e]; funext s
    simp only [turnOne, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hs : s = r
    · simp [hs]
    · simp [hs]
  · intro u hu
    rw [mem_sphere_zero_iff_norm] at hu
    rw [Metric.mem_closure_iff]
    intro d hd
    obtain ⟨w, w0, h⟩ := squares_come_near_every_turn u hu d hd
    exact ⟨_, a w w0, by rw [dist_comm, dist_eq_norm]; exact h⟩

/-- **7. A later test sees every such turn.** With two or more rings, whatever turn of one ring against the others a loop
makes, unless it is none, some question put afterwards returns differently from before. -/
theorem a_later_test_sees_every_turn_of_one_ring (hn : 2 ≤ n) (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n))
    (hT : ∀ o, Tests (T o) o) (r : Fin n) (z : ℂ) (hz : z ≠ 1) (L : ℕ) (S : List (List (RMove n))) (hS : LoopNum L S)
    (e : turnOf L S = turnOne r z) : ∃ (P : List (Outs n)) (q : List (RMove n)),
      shareAt eps T 1 (endsAfter S P) [q] ≠ shareAt eps T 1 P [q] := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ r := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne r
  have l0 : (L : ℝ) ≠ 0 := by have := hS.1; exact_mod_cast (show L ≠ 0 by omega)
  have z1 : ‖z‖ = 1 := by
    refine a_sector_turn_has_size_one r z ⟨L, S, hS, ?_⟩
    rw [e]; funext s
    simp only [turnOne, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hs : s = r <;> simp [hs]
  have zz := size_one_inv z z1
  let q : List (RMove n) := [RMove.exch (Equiv.swap r j)]
  let x : Fin n → ℂ := fun _ => 1
  let y : Fin n → ℂ := fun s => if s = r then z else 1
  have hx : famNum [(fun _ => false : Outs n)] = x := by funext s; simp [famNum, phases, ph, x]
  have hy : famNum (endsAfter S [(fun _ => false : Outs n)]) = (L : ℂ) • y := by
    have : runNum S = (L : ℝ) • turnOne r z := by rw [← e, turnOf, smul_smul, mul_inv_cancel₀ l0, one_smul]
    rw [endsAfter_num, hx, this, smul_mulVec]
    funext s; simp [turnOne, mulVec_diagonal, x, y]
  have act : ∀ v : Fin n → ℂ, ract q *ᵥ v = fun s => v (Equiv.swap r j s) := by
    intro v; rw [show ract q = P (Equiv.swap r j) by simp [q, ract, rmat]]; funext s; simp [P, Matrix.mulVec, dotProduct]
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have t1 : twoEnded x x 1 = n := by simp [twoEnded, dotProduct, x]
  have t2 : twoEnded x x (ract q) = n := by
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]; rw [act]; simp [dotProduct, x]
  have t3 : twoEnded y y 1 = n := by
    have : ∀ s, star (y s) * y s = 1 := fun s => by
      simp only [y]; split_ifs
      · exact zz
      · simp
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk, one_mulVec, dotProduct, Pi.star_apply, this]; simp
  have t4 : twoEnded y y (ract q) = n + 2 * (z.re - 1) := by
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]; rw [act]
    have term : ∀ s, star y s * y (Equiv.swap r j s) = 1 + (if s = r then star z - 1 else 0) + (if s = j then z - 1 else 0) := by
      intro s
      by_cases h1 : s = r
      · subst h1; rw [Equiv.swap_apply_left]; simp [y, hj, hj.symm]
      · by_cases h2 : s = j
        · subst h2; rw [Equiv.swap_apply_right]; simp [y, hj]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [y, h1, h2]
    simp only [dotProduct, term, Finset.sum_add_distrib]
    simp; ring
  have pull : ∀ M : Mt n, twoEnded ((L : ℂ) • y) ((L : ℂ) • y) M = L * L * twoEnded y y M := by
    intro M
    simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      show star (L : ℂ) * (L : ℂ) = ((L * L : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  refine ⟨[fun _ => false], q, fun h => hz ?_⟩
  have s1 : shareAt eps T 1 [(fun _ => false : Outs n)] [q] = 1 := by
    rw [shareAt, paidAt_eq eps T hT, paidAt_eq eps T hT, reference_num, map_smul, hx, show runNum [q] = ract q by simp [runNum], t1, t2]
    push_cast; rw [smul_eq_mul, one_mul]; apply div_self; positivity
  have s2 : shareAt eps T 1 (endsAfter S [(fun _ => false : Outs n)]) [q] = (n + (n + 2 * (z.re - 1))) / (2 * n) := by
    rw [shareAt, paidAt_eq eps T hT, paidAt_eq eps T hT, reference_num, map_smul, hy, show runNum [q] = ract q by simp [runNum],
      pull, pull, t3, t4]
    push_cast; rw [smul_eq_mul]; field_simp; ring
  rw [s1, s2, div_eq_one_iff_eq (by positivity)] at h
  have re1 : z.re = 1 := by linarith
  have im0 : z.im = 0 := by
    have : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, z1]; norm_num
    rw [Complex.normSq_apply, re1] at this
    nlinarith
  exact Complex.ext (by simp [re1]) (by simp [im0])

/-- **8. One orientation, ring to ring.** A loop that takes ring `r` to ring `s` takes each turn of ring `r` to the same turn of
ring `s`, and never to its reverse. A loop that brings ring `r` back to itself leaves its turns as they are. So the
orientation has no twist to carry round. -/
theorem a_turn_carried_to_another_ring_keeps_its_way_round (r s : Fin n) (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) (c : ℂ)
    (e : turnOf L S *ᵥ Pi.single r 1 = c • Pi.single s 1) (z : ℂ) :
    turnOf L S * turnOne r z * turnOf L (back S) = turnOne s z := by
  obtain ⟨a, _, u2, _, _⟩ := a_loop_keeps_the_ledger_form L S h
  set Un := turnOf L S with hU
  have col : ∀ i, Un i r = c * (if i = s then 1 else 0) := by
    intro i
    have := congrFun e i
    simpa [mulVec_single_one, Pi.single_apply] using this
  have cc : c * star c = 1 := by
    have := congrFun (congrFun (turnOf_unitary L S h) r) r
    rw [← hU, mul_apply] at this
    simp only [conjTranspose_apply, col, one_apply_eq] at this
    simp at this
    rw [mul_comm]; simpa using this
  have one : ∀ t : Fin n, turnOne t z = 1 + (z - 1) • Matrix.single t t 1 := by
    intro t; ext i j
    simp only [turnOne, diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; by_cases ht : i = t
      · subst ht; simp
      · simp [ht, Ne.symm ht]
    · have : ¬(t = i ∧ t = j) := fun q => hij (q.1.symm.trans q.2)
      simp [hij, this]
  have mid : Un * Matrix.single r r 1 * turnOf L (back S) = Matrix.single s s 1 := by
    rw [a]; ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp only [Matrix.mul_single_apply_same, conjTranspose_apply, col, mul_one, Matrix.single_apply]
      by_cases hi : i = s <;> by_cases hj : j = s
      · subst hi; subst hj; simpa using cc
      · subst hi; simp [hj, Ne.symm hj]
      · subst hj; simp [hi, Ne.symm hi]
      · simp [hi, Ne.symm hi]
    · intro b _ hb; rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
    · simp
  rw [one r, one s, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, u2, Matrix.mul_smul, Matrix.smul_mul, mid]

/-- **9. The half turn.** Two common knocks turn every output over, and take every ring's number to its opposite. It is the
only turn, but none, that done twice is nothing. -/
theorem the_half_turn : (∀ o : Outs n, cknock (cknock o) = fun x => !o x) ∧ (∀ o : Outs n, phases (cknock (cknock o)) = -phases o) ∧
    ∀ z : ℂ, z ^ 2 = 1 → z ≠ 1 → z = -1 := by
  refine ⟨fun o => ?_, fun o => ?_, fun z h h1 => by
    have : (z - 1) * (z + 1) = 0 := by linear_combination h
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1))⟩
  · funext x; obtain ⟨r, b⟩ := x; cases b <;> simp [cknock]
  · rw [common_knock_num, common_knock_num, smul_smul, Complex.I_mul_I, neg_one_smul]

/-- **10. The knocks of single rings and the exchanges generate the readout.** -/
theorem the_moves_generate : Algebra.adjoin ℝ (Set.range (rmat (n := n))) = ⊤ := by
  have runs : ∀ w : List (RMove n), ract w ∈ Algebra.adjoin ℝ (Set.range (rmat (n := n))) := by
    intro w
    induction w with
    | nil => exact one_mem _
    | cons k w ih => exact mul_mem (Algebra.subset_adjoin ⟨k, rfl⟩) ih
  rw [eq_top_iff]
  intro M _
  obtain ⟨X, rfl⟩ := mat_onto M
  induction every_formal_sum_is_of_runs X using Submodule.span_induction with
  | mem Y h => obtain ⟨w, rfl⟩ := h; rw [mat_run]; exact runs w
  | zero => rw [map_zero]; exact zero_mem _
  | add Y Z _ _ hY hZ => rw [map_add]; exact add_mem (hY trivial) (hZ trivial)
  | smul r Y _ hY => rw [map_smul]; exact Subalgebra.smul_mem _ (hY trivial) r

end APFSib.K3OnTheOccupant
