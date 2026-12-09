/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_two_ways_at_a_place_through_any_links_with_the_bridge_for_each_make_a_composite_whose_product_effects_and_states_are_kronecker_products_so_item_v_and_KTensor_hold
title: Two ways through any links, both at a place, with the bridge at that place for each way, make a composite in the far end's terms whose effects and states of product form are the Kronecker products of the two ways', read through the corners in row; so item (v) holds with a unitary isometry and KTensor holds, at every place and under the tube form
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 15:54 Pacific: "Proceed" (Amendment F, item 2 of Sib's half:
 composites, item (v) and KTensor, for two ways through the joint). The author, 15:49: "Mixtures of raw states
 only". The builder's row 112 (the bridge and its representation's four fields) and row 104 (Composite,
 CompositeRep, KTensor). Sib's row 111 (composite_from_reindexed_kronecker). This seat's Def filed with this file (the joint beside
 the bridge).
status: Theorems about the joint beside the bridge as defined in the Def filed with this file. The links L and the place p are
 free.
statement: in words.
 1. Each way's list of steps with no making, run on a joint field, acts on that way's factor alone, as the one way's
    list acts on a field. A joint held with both ways at p stays at p for the way not yet run.
 2. So the joint read at a corner of two places, after the first way's list and then the second's, is the joint's
    four numbers weighed by the two ways' rows; its square size is the square size of the joint's vector against
    the row of the pair.
 3. Over all pairs of outcomes, the row of the pair's outer products sum to two to the two lists' ticks times one.
 4. So the joint's matrices meet items (i) to (iv) on a carrier of rank four: every effect is a positive contraction,
    every state a density matrix, each pair of measurements' effects sum to one, and the world's weight is the real
    part of the trace.
 5. An effect of each way, made an effect of the joint, is given the Kronecker product of the two ways' matrices,
    read through the corners in row; and so is a mixture of each way, made a mixture of the joint.
 6. So, by row 111, the composite has a composite representation, each way's of rank two and the joint's of rank
    four, whose isometry is the corners in row; it is unitary, so KTensor holds. In particular under the tube form,
    at every place.
note: The joint's measurements here are pairs of the bridge's measurements, the first way's run and then the
 second's. Joint words that are not of that form (the tie's makings, the common quarter turn, interleaved words)
 are not measurements of this fragment. The joint's states are mixtures of joints held with both ways at p.
 Saturation for the joint is not touched. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoWaysAtAPlaceAsPaper5sJointFragmentMixturesOfJointsHeldThereAndPairsOfWordsReadAtEveryPairOfPlacesAndSides
import Theorems.Thm_APFSib_a_composite_whose_product_effects_are_the_kronecker_products_of_its_two_parts_read_through_a_reindexing_has_a_composite_representation_whose_isometry_is_unitary
import Theorems.Thm_APFBridge_one_way_at_a_place_through_any_links_meets_Paper_5s_sound_target_items_i_to_iv_on_a_carrier_of_rank_two_and_one_rank_serves_every_place
import Mathlib.Data.Complex.BigOperators
set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links

namespace APFSib.JointBridge
open APFBridge

theorem swap_swap (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.swapJ J) = J := by
  rcases J with ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  rfl

theorem runFirst_slice (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (hl : NoMake l) :
    ∀ (Ψ : APFPaper6.TwoWaysGrid.JField) (q : V3),
      (fun p' => (APFPaper6.TwoWaysGrid.swapJ (APFOne.TubeJoint.runFirst L l Ψ p' q)).1) =
        APFOne.Mirror.runThrough L l (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).1) ∧
      (fun p' => (APFPaper6.TwoWaysGrid.swapJ (APFOne.TubeJoint.runFirst L l Ψ p' q)).2) =
        APFOne.Mirror.runThrough L l (fun p' => (APFPaper6.TwoWaysGrid.swapJ (Ψ p' q)).2) := by
  induction l with
  | nil => intro Ψ q; exact ⟨rfl, rfl⟩
  | cons st l ih =>
    intro Ψ q
    have ih' := ih (noMake_tail hl)
    cases st with
    | tick k =>
      obtain ⟨h1, h2⟩ := ih' (tickFirstThrough k (L k) Ψ) q
      simp only [APFOne.TubeJoint.runFirst, APFOne.Mirror.runThrough]
      exact ⟨h1, h2⟩
    | make q' s => exact absurd rfl (hl _ (List.mem_cons_self) q' s)
    | knock =>
      obtain ⟨h1, h2⟩ := ih' (turnFirstAtEach (fun _ => 1) Ψ) q
      simp only [APFOne.TubeJoint.runFirst, APFOne.Mirror.runThrough]
      exact ⟨h1, h2⟩

theorem runSecond_slice (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (hl : NoMake l) :
    ∀ (Ψ : APFPaper6.TwoWaysGrid.JField) (p : V3),
      (fun q' => (APFOne.TubeJoint.runSecond L l Ψ p q').1) =
        APFOne.Mirror.runThrough L l (fun q' => (Ψ p q').1) ∧
      (fun q' => (APFOne.TubeJoint.runSecond L l Ψ p q').2) =
        APFOne.Mirror.runThrough L l (fun q' => (Ψ p q').2) := by
  induction l with
  | nil => intro Ψ p; exact ⟨rfl, rfl⟩
  | cons st l ih =>
    intro Ψ p
    have ih' := ih (noMake_tail hl)
    cases st with
    | tick k =>
      obtain ⟨h1, h2⟩ := ih' (tickSecondThrough k (L k) Ψ) p
      simp only [APFOne.TubeJoint.runSecond, APFOne.Mirror.runThrough]
      exact ⟨h1, h2⟩
    | make q' s => exact absurd rfl (hl _ (List.mem_cons_self) q' s)
    | knock =>
      obtain ⟨h1, h2⟩ := ih' (turnSecondAtEach (fun _ => 1) Ψ) p
      simp only [APFOne.TubeJoint.runSecond, APFOne.Mirror.runThrough]
      exact ⟨h1, h2⟩

theorem run_zero (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) :
    APFOne.Mirror.runThrough L l (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) = fun _ => ⟨0, 0, 0, 0⟩ := by
  have h := runThrough_lin2 L 0 0 l (fun _ => (⟨0, 0, 0, 0⟩ : Num4)) (fun _ => (⟨0, 0, 0, 0⟩ : Num4))
  have e : (fun _ : V3 => lin2 0 0 (⟨0, 0, 0, 0⟩ : Num4) ⟨0, 0, 0, 0⟩) = fun _ => (⟨0, 0, 0, 0⟩ : Num4) := by
    funext _; simp [lin2]
  rw [e] at h
  rw [h]
  funext _
  simp [lin2]


theorem first_off (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (hl : NoMake l) (p : V3)
    (J : APFPaper6.TwoWays.Joint2) (q : V3) (hq : q ≠ p) (p' : V3) :
    APFOne.TubeJoint.runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p' q = APFPaper6.TwoWaysGrid.zeroJ := by
  obtain ⟨h1, h2⟩ := runFirst_slice L l hl (APFPaper6.TwoWaysGrid.onlyAtJ p p J) q
  have z1 : (fun p'' => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ p p J p'' q)).1) =
      fun _ => (⟨0, 0, 0, 0⟩ : Num4) := by
    funext p''
    simp [APFPaper6.TwoWaysGrid.onlyAtJ, hq, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  have z2 : (fun p'' => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ p p J p'' q)).2) =
      fun _ => (⟨0, 0, 0, 0⟩ : Num4) := by
    funext p''
    simp [APFPaper6.TwoWaysGrid.onlyAtJ, hq, APFPaper6.TwoWaysGrid.swapJ, APFPaper6.TwoWaysGrid.zeroJ]
  have a1 := congrFun h1 p'
  have a2 := congrFun h2 p'
  rw [z1, run_zero] at a1
  rw [z2, run_zero] at a2
  set X := APFOne.TubeJoint.runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p' q
  calc X = APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.swapJ X) := (swap_swap X).symm
    _ = APFPaper6.TwoWaysGrid.swapJ ((APFPaper6.TwoWaysGrid.swapJ X).1, (APFPaper6.TwoWaysGrid.swapJ X).2) := rfl
    _ = APFPaper6.TwoWaysGrid.zeroJ := by
      simp only at a1 a2
      rw [a1, a2]
      rfl

theorem vec_ix (s : Bool) (X : Num4) : vec X (APFSib.Place.ix s) = cpart s X := by
  cases s <;> rfl

theorem toC_one (J : APFPaper6.TwoWays.Joint2) (j : Fin 2) : APFSib.Place.toC J (0, j) = vec J.1 j := by
  fin_cases j <;> rfl

theorem toC_two (J : APFPaper6.TwoWays.Joint2) (j : Fin 2) : APFSib.Place.toC J (1, j) = vec J.2 j := by
  fin_cases j <;> rfl

theorem toC_swap_one (J : APFPaper6.TwoWays.Joint2) (i : Fin 2) :
    APFSib.Place.toC J (i, 0) = vec (APFPaper6.TwoWaysGrid.swapJ J).1 i := by
  fin_cases i <;> rfl

theorem toC_swap_two (J : APFPaper6.TwoWays.Joint2) (i : Fin 2) :
    APFSib.Place.toC J (i, 1) = vec (APFPaper6.TwoWaysGrid.swapJ J).2 i := by
  fin_cases i <;> rfl

/-- The first way's list read at `q1` on side `s1`, from a joint held with both ways at `p`. -/
theorem first_read (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (hl : NoMake l) (p : V3)
    (J : APFPaper6.TwoWays.Joint2) (q1 : V3) (s1 : Bool) (j : Fin 2) :
    APFSib.Place.toC (APFOne.TubeJoint.runFirst L l (APFPaper6.TwoWaysGrid.onlyAtJ p p J) q1 p)
        (APFSib.Place.ix s1, j) =
      ∑ a : Fin 2, APFSib.Place.toC J (a, j) * row L l p q1 s1 a := by
  obtain ⟨h1, h2⟩ := runFirst_slice L l hl (APFPaper6.TwoWaysGrid.onlyAtJ p p J) p
  have o1 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ p p J p' p)).1) =
      APFPaper6.MarkGrid.onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).1 := by
    funext p'
    by_cases h : p' = p
    · subst h; simp [APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.MarkGrid.onlyAt]
    · simp [APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.MarkGrid.onlyAt, h, APFPaper6.TwoWaysGrid.swapJ,
        APFPaper6.TwoWaysGrid.zeroJ]
  have o2 : (fun p' => (APFPaper6.TwoWaysGrid.swapJ (APFPaper6.TwoWaysGrid.onlyAtJ p p J p' p)).2) =
      APFPaper6.MarkGrid.onlyAt p (APFPaper6.TwoWaysGrid.swapJ J).2 := by
    funext p'
    by_cases h : p' = p
    · subst h; simp [APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.MarkGrid.onlyAt]
    · simp [APFPaper6.TwoWaysGrid.onlyAtJ, APFPaper6.MarkGrid.onlyAt, h, APFPaper6.TwoWaysGrid.swapJ,
        APFPaper6.TwoWaysGrid.zeroJ]
  rw [o1] at h1
  rw [o2] at h2
  rw [Fin.sum_univ_two]
  fin_cases j
  · show APFSib.Place.toC _ (APFSib.Place.ix s1, 0) = APFSib.Place.toC J (0, 0) * _ + APFSib.Place.toC J (1, 0) * _
    rw [toC_swap_one, vec_ix, congrFun h1 q1, cpart_run, toC_swap_one, toC_swap_one]
  · show APFSib.Place.toC _ (APFSib.Place.ix s1, 1) = APFSib.Place.toC J (0, 1) * _ + APFSib.Place.toC J (1, 1) * _
    rw [toC_swap_two, vec_ix, congrFun h2 q1, cpart_run, toC_swap_two, toC_swap_two]


/-- The joint read at a corner of two places: the first way's list run, then the second's, from a joint held with
both ways at `p`, is the joint's four numbers weighed by the two ways' rows. -/
theorem joint_amp (L : APFOne.Quarter.LinksQ) (l1 l2 : List APFOne.Mirror.OneStep) (hl1 : NoMake l1)
    (hl2 : NoMake l2) (p q1 q2 : V3) (s1 s2 : Bool) (J : APFPaper6.TwoWays.Joint2) :
    APFSib.Place.toC (APFOne.TubeJoint.runSecond L l2 (APFOne.TubeJoint.runFirst L l1
        (APFPaper6.TwoWaysGrid.onlyAtJ p p J)) q1 q2) (APFSib.Place.ix s1, APFSib.Place.ix s2) =
      ∑ a : Fin 2, ∑ b : Fin 2, APFSib.Place.toC J (a, b) * row L l1 p q1 s1 a * row L l2 p q2 s2 b := by
  set Ψ1 := APFOne.TubeJoint.runFirst L l1 (APFPaper6.TwoWaysGrid.onlyAtJ p p J) with hΨ1
  obtain ⟨g1, g2⟩ := runSecond_slice L l2 hl2 Ψ1 q1
  have f1 : (fun q => (Ψ1 q1 q).1) = APFPaper6.MarkGrid.onlyAt p (Ψ1 q1 p).1 := by
    funext q
    by_cases hq : q = p
    · subst hq; simp [APFPaper6.MarkGrid.onlyAt]
    · rw [hΨ1, first_off L l1 hl1 p J q hq]
      simp [APFPaper6.MarkGrid.onlyAt, hq, APFPaper6.TwoWaysGrid.zeroJ]
  have f2 : (fun q => (Ψ1 q1 q).2) = APFPaper6.MarkGrid.onlyAt p (Ψ1 q1 p).2 := by
    funext q
    by_cases hq : q = p
    · subst hq; simp [APFPaper6.MarkGrid.onlyAt]
    · rw [hΨ1, first_off L l1 hl1 p J q hq]
      simp [APFPaper6.MarkGrid.onlyAt, hq, APFPaper6.TwoWaysGrid.zeroJ]
  have k1 := congrFun g1 q2
  have k2 := congrFun g2 q2
  rw [f1] at k1
  rw [f2] at k2
  have outer : APFSib.Place.toC (APFOne.TubeJoint.runSecond L l2 Ψ1 q1 q2)
      (APFSib.Place.ix s1, APFSib.Place.ix s2) =
      ∑ b : Fin 2, APFSib.Place.toC (Ψ1 q1 p) (APFSib.Place.ix s1, b) * row L l2 p q2 s2 b := by
    rw [Fin.sum_univ_two]
    cases s1
    · show APFSib.Place.toC _ (1, APFSib.Place.ix s2) =
        APFSib.Place.toC (Ψ1 q1 p) (1, 0) * _ + APFSib.Place.toC (Ψ1 q1 p) (1, 1) * _
      rw [toC_two, vec_ix, k2, cpart_run, toC_two, toC_two]
    · show APFSib.Place.toC _ (0, APFSib.Place.ix s2) =
        APFSib.Place.toC (Ψ1 q1 p) (0, 0) * _ + APFSib.Place.toC (Ψ1 q1 p) (0, 1) * _
      rw [toC_one, vec_ix, k1, cpart_run, toC_one, toC_one]
  rw [outer]
  have fr : ∀ b, APFSib.Place.toC (Ψ1 q1 p) (APFSib.Place.ix s1, b) =
      ∑ a : Fin 2, APFSib.Place.toC J (a, b) * row L l1 p q1 s1 a := fun b => first_read L l1 hl1 p J q1 s1 b
  simp only [fr, Finset.sum_mul]
  rw [Finset.sum_comm]


theorem sum_corners (f : Fin 2 × Fin 2 → ℂ) : ∑ k : Fin 4, f (corners.symm k) = ∑ a : Fin 2, ∑ b : Fin 2, f (a, b) := by
  rw [Equiv.sum_comp corners.symm f, Fintype.sum_prod_type]

/-- The joint's weight at a corner is the square size of its four numbers weighed by the row of the pair. -/
theorem jreading_eq (L : APFOne.Quarter.LinksQ) (m : JMeas) (p : V3) (o : JOut p m) (J : APFPaper6.TwoWays.Joint2) :
    jreading L m p o J = Complex.normSq (∑ k, jvec J k * jrow L m p o k) := by
  unfold jreading
  rw [joint_amp L m.1.1 m.2.1 m.1.2 m.2.2]
  congr 1
  simp only [jvec, jrow]
  rw [sum_corners (fun x => APFSib.Place.toC J x * (row L m.1.1 p o.1.1.1 o.1.2 x.1 * row L m.2.1 p o.2.1.1 o.2.2 x.2))]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

theorem one_corners (k l : Fin 4) : (1 : Matrix (Fin 4) (Fin 4) ℂ) k l =
    (1 : Matrix (Fin 2) (Fin 2) ℂ) (corners.symm k).1 (corners.symm l).1 *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (corners.symm k).2 (corners.symm l).2 := by
  have e : k = l ↔ (corners.symm k).1 = (corners.symm l).1 ∧ (corners.symm k).2 = (corners.symm l).2 := by
    rw [← Prod.ext_iff, corners.symm.injective.eq_iff]
  simp only [Matrix.one_apply]
  by_cases h1 : (corners.symm k).1 = (corners.symm l).1 <;> by_cases h2 : (corners.symm k).2 = (corners.symm l).2 <;>
    simp [h1, h2, e]

theorem herm_outerN (a : Fin 4 → ℂ) : APFTarget.Herm (outerN a) := by
  intro i j
  simp only [outerN, star_mul', star_star]
  ring

theorem form_outerN (a v : Fin 4 → ℂ) :
    (∑ i, ∑ j, star (v i) * outerN a i j * v j) = star (∑ i, a i * v i) * (∑ j, a j * v j) := by
  rw [star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [outerN, star_mul']
  ring

theorem pos_outerN (a : Fin 4 → ℂ) : APFTarget.Pos (outerN a) := by
  refine ⟨herm_outerN a, fun v => ?_⟩
  rw [form_outerN, re_star_mul_self]
  exact Complex.normSq_nonneg _

theorem pos_cmulN {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : APFTarget.Pos M) (c : ℝ) (hc : 0 ≤ c) :
    APFTarget.Pos (fun i j => (c : ℂ) * M i j) := by
  refine ⟨fun i j => ?_, fun v => ?_⟩
  · show (c : ℂ) * M j i = star ((c : ℂ) * M i j)
    rw [hM.1 i j, star_mul', Complex.star_def, Complex.conj_ofReal]
  · have e : (∑ i, ∑ j, star (v i) * ((c : ℂ) * M i j) * v j) =
        (c : ℂ) * ∑ i, ∑ j, star (v i) * M i j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [e, Complex.re_ofReal_mul]
    exact mul_nonneg hc (hM.2 v)

theorem pos_entry_sumN {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ k ∈ s, APFTarget.Pos (M k)) : APFTarget.Pos (fun i j => ∑ k ∈ s, M k i j) := by
  have e : (fun i j => ∑ k ∈ s, M k i j) = ∑ k ∈ s, M k := by
    funext i j
    rw [APFTarget.msum_apply]
  rw [e]
  exact APFTarget.pos_sum s M h

theorem ketN_eq_outerN (u : Fin 4 → ℂ) : ketN u = outerN (fun i => star (u i)) := by
  funext i j
  simp only [ketN, outerN, star_star]

/-- A pair of measurements' outer products over all pairs of outcomes sum to two to the ticks times one. -/
theorem jrow_sums (L : APFOne.Quarter.LinksQ) (p : V3) (m : JMeas) (k l : Fin 4) :
    ∑ o : JOut p m, outerN (jrow L m p o) k l =
      (((2 : ℝ) ^ jticks m : ℝ) : ℂ) * (1 : Matrix (Fin 4) (Fin 4) ℂ) k l := by
  have e : ∀ o : JOut p m, outerN (jrow L m p o) k l =
      outer (row L m.1.1 p o.1.1.1 o.1.2) (corners.symm k).1 (corners.symm l).1 *
        outer (row L m.2.1 p o.2.1.1 o.2.2) (corners.symm k).2 (corners.symm l).2 := by
    intro o
    simp only [outerN, jrow, outer, star_mul']
    ring
  have h : ∑ o : JOut p m, outerN (jrow L m p o) k l =
      (∑ o1 : Out p m.1, outer (row L m.1.1 p o1.1.1 o1.2) (corners.symm k).1 (corners.symm l).1) *
        (∑ o2 : Out p m.2, outer (row L m.2.1 p o2.1.1 o2.2) (corners.symm k).2 (corners.symm l).2) := by
    rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    exact Finset.sum_congr rfl (fun o1 _ => Finset.sum_congr rfl (fun o2 _ => e (o1, o2)))
  rw [h, row_sums, row_sums, one_corners, jticks, pow_add]
  push_cast
  ring

theorem coef_mul (t : ℕ) : (((1 : ℝ) / (2 : ℝ) ^ t : ℝ) : ℂ) * (((2 : ℝ) ^ t : ℝ) : ℂ) = 1 := coef_eq t

/-- (i) Every effect of the joint is a positive contraction. -/
theorem jeffects_pos (L : APFOne.Quarter.LinksQ) (p : V3) (x : JEff p) :
    APFTarget.PosContraction (effJ L p x) := by
  have hc : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ jticks x.1 := by positivity
  refine ⟨?_, ?_⟩
  · exact pos_cmulN (pos_entry_sumN _ _ (fun o _ => pos_outerN _)) _ hc
  · have e : (1 - effJ L p x) = fun i j => (((1 : ℝ) / (2 : ℝ) ^ jticks x.1 : ℝ) : ℂ) *
        ∑ o ∈ x.2ᶜ, outerN (jrow L x.1 p o) i j := by
      funext i j
      rw [Matrix.sub_apply]
      simp only [effJ]
      have hs := jrow_sums L p x.1 i j
      rw [← Finset.sum_add_sum_compl x.2] at hs
      have h1 : (1 : Matrix (Fin 4) (Fin 4) ℂ) i j =
          (((1 : ℝ) / (2 : ℝ) ^ jticks x.1 : ℝ) : ℂ) * ((((2 : ℝ) ^ jticks x.1 : ℝ) : ℂ) *
            (1 : Matrix (Fin 4) (Fin 4) ℂ) i j) := by
        rw [← mul_assoc, coef_mul, one_mul]
      rw [h1, ← hs]
      ring
    rw [e]
    exact pos_cmulN (pos_entry_sumN _ _ (fun o _ => pos_outerN _)) _ hc

/-- (iii) The effects of each pair of measurements sum to one. -/
theorem jmeas_sum (L : APFOne.Quarter.LinksQ) (p : V3) (m : JMeas) :
    (∑ o : JOut p m, effJ L p ⟨m, {o}⟩) = 1 := by
  funext i j
  rw [APFTarget.msum_apply]
  have e : ∀ o : JOut p m, effJ L p ⟨m, {o}⟩ i j =
      (((1 : ℝ) / (2 : ℝ) ^ jticks m : ℝ) : ℂ) * outerN (jrow L m p o) i j := by
    intro o
    simp only [effJ, Finset.sum_singleton]
  rw [Finset.sum_congr rfl (fun o _ => e o), ← Finset.mul_sum, jrow_sums, ← mul_assoc, coef_mul, one_mul]

theorem normSq_jvec (J : APFPaper6.TwoWays.Joint2) :
    ∑ k, Complex.normSq (jvec J k) = (jweight J : ℝ) := by
  simp only [jvec]
  rw [Equiv.sum_comp corners.symm (fun x => Complex.normSq (APFSib.Place.toC J x)), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, toC_one, toC_two]
  rw [jweight]
  push_cast
  rw [← normSq_vec, ← normSq_vec]

theorem jweight_pos (J : APFPaper6.TwoWays.Joint2) (h : jweight J ≠ 0) : (0 : ℝ) < (jweight J : ℝ) := by
  have h0 : 0 ≤ jweight J := by unfold jweight weight; positivity
  exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h)

/-- (ii) Every state of the joint is a density matrix. -/
theorem jstates_density (s : JMix) : APFTarget.Density (rhoJ s) := by
  refine ⟨?_, ?_⟩
  · refine pos_entry_sumN Finset.univ (fun k => fun i j =>
      ((((s.2.1 k).1 : ℝ) / (jweight (s.2.1 k).2 : ℝ) : ℝ) : ℂ) * ketN (jvec (s.2.1 k).2) i j) (fun k _ => ?_)
    have hw := jweight_pos _ (s.2.2.1 k).2
    have hq : (0 : ℝ) ≤ ((s.2.1 k).1 : ℝ) := by exact_mod_cast (s.2.2.1 k).1
    rw [ketN_eq_outerN]
    exact pos_cmulN (pos_outerN _) _ (div_nonneg hq hw.le)
  · unfold APFTarget.tr rhoJ
    rw [Finset.sum_comm]
    have e : ∀ k, ∑ i : Fin 4, ((((s.2.1 k).1 : ℝ) / (jweight (s.2.1 k).2 : ℝ) : ℝ) : ℂ) *
        ketN (jvec (s.2.1 k).2) i i = (((s.2.1 k).1 : ℝ) : ℂ) := by
      intro k
      have hw := jweight_pos _ (s.2.2.1 k).2
      rw [← Finset.mul_sum]
      have h2 : ∑ i : Fin 4, ketN (jvec (s.2.1 k).2) i i = ((jweight (s.2.1 k).2 : ℝ) : ℂ) := by
        rw [← normSq_jvec, Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [ketN, Complex.star_def]
        rw [Complex.mul_conj]
      rw [h2, ← Complex.ofReal_mul]
      congr 1
      field_simp
    rw [Finset.sum_congr rfl (fun k _ => e k), ← Complex.ofReal_sum]
    have h1 : ∑ k, (((s.2.1 k).1 : ℚ) : ℝ) = 1 := by
      rw [show ∑ k, (((s.2.1 k).1 : ℚ) : ℝ) = ((∑ k, (s.2.1 k).1 : ℚ) : ℝ) from
        (map_sum (Rat.castHom ℝ) _ _).symm, s.2.2.2]
      simp
    rw [h1, Complex.ofReal_one]


theorem sum4 {ι κ : Type} (sI : Finset ι) (sO : Finset κ) (f : Fin 4 → Fin 4 → ι → κ → ℂ) :
    ∑ k, ∑ l, ∑ i ∈ sI, ∑ o ∈ sO, f k l i o = ∑ i ∈ sI, ∑ o ∈ sO, ∑ k, ∑ l, f k l i o := by
  calc ∑ k, ∑ l, ∑ i ∈ sI, ∑ o ∈ sO, f k l i o = ∑ k, ∑ i ∈ sI, ∑ l, ∑ o ∈ sO, f k l i o :=
        Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ i ∈ sI, ∑ k, ∑ l, ∑ o ∈ sO, f k l i o := Finset.sum_comm
    _ = ∑ i ∈ sI, ∑ k, ∑ o ∈ sO, ∑ l, f k l i o :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => Finset.sum_comm))
    _ = ∑ i ∈ sI, ∑ o ∈ sO, ∑ k, ∑ l, f k l i o := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

/-- (iv) The world's weight of an effect of the joint on a mixture is the real part of the trace of their
product. -/
theorem jweight_trace (L : APFOne.Quarter.LinksQ) (p : V3) (s : JMix) (x : JEff p) :
    jointWeight L p s x = (APFTarget.tr (rhoJ s * effJ L p x)).re := by
  set W : Fin s.1 → ℝ := fun i => ((s.2.1 i).1 : ℝ) / (jweight (s.2.1 i).2 : ℝ) with hW
  set C : ℝ := (1 : ℝ) / (2 : ℝ) ^ jticks x.1 with hC
  set u : Fin s.1 → Fin 4 → ℂ := fun i => jvec (s.2.1 i).2 with hu
  set a : JOut p x.1 → Fin 4 → ℂ := fun o => jrow L x.1 p o with ha
  have key : APFTarget.tr (rhoJ s * effJ L p x) =
      ∑ i, ∑ o ∈ x.2, ((W i * C : ℝ) : ℂ) * ((∑ k, u i k * a o k) * star (∑ l, u i l * a o l)) := by
    unfold APFTarget.tr
    simp only [Matrix.mul_apply]
    have hr : ∀ k l, rhoJ s k l = ∑ i, (W i : ℂ) * ketN (u i) k l := fun k l => rfl
    have he : ∀ k l, effJ L p x k l = (C : ℂ) * ∑ o ∈ x.2, outerN (a o) k l := fun k l => rfl
    simp only [hr, he, prod_sums]
    rw [sum4]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun o _ => ?_))
    rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [ketN, outerN, star_mul']
    push_cast
    ring
  rw [key, Complex.re_sum]
  unfold jointWeight
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.re_sum]
  have hw := jweight_pos _ (s.2.2.1 i).2
  have e : ∀ o ∈ x.2, (((W i * C : ℝ) : ℂ) * ((∑ k, u i k * a o k) * star (∑ l, u i l * a o l))).re =
      W i * C * jreading L x.1 p o (s.2.1 i).2 := by
    intro o _
    rw [Complex.re_ofReal_mul, jreading_eq, mul_comm (∑ k, u i k * a o k), re_star_mul_self]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hW, hC]
  field_simp

/-- Item (v) on the bridge's names: an effect of each way, made an effect of the joint, is given the Kronecker
product of the two ways' matrices, read through the corners in row. -/
theorem effJ_pair (L : APFOne.Quarter.LinksQ) (p : V3) (a b : Eff p) (k l : Fin 4) :
    effJ L p (pairEf p a b) k l =
      APFTarget.kron (effOf L p a) (effOf L p b) (corners.symm k) (corners.symm l) := by
  have e : ∀ o : JOut p (a.1, b.1), outerN (jrow L (a.1, b.1) p o) k l =
      outer (row L a.1.1 p o.1.1.1 o.1.2) (corners.symm k).1 (corners.symm l).1 *
        outer (row L b.1.1 p o.2.1.1 o.2.2) (corners.symm k).2 (corners.symm l).2 := by
    intro o
    simp only [outerN, jrow, outer, star_mul']
    ring
  have h : ∑ o ∈ (pairEf p a b).2, outerN (jrow L (pairEf p a b).1 p o) k l =
      (∑ o1 ∈ a.2, outer (row L a.1.1 p o1.1.1 o1.2) (corners.symm k).1 (corners.symm l).1) *
        (∑ o2 ∈ b.2, outer (row L b.1.1 p o2.1.1 o2.2) (corners.symm k).2 (corners.symm l).2) := by
    rw [Finset.sum_mul_sum]
    simp only [pairEf]
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl (fun o1 _ => Finset.sum_congr rfl (fun o2 _ => e (o1, o2)))
  simp only [effJ, APFTarget.kron, effOf]
  rw [h]
  simp only [pairEf, jticks, pow_add]
  push_cast
  ring


theorem toC_pairOf (v w : Num4) (i j : Fin 2) :
    APFSib.Place.toC (APFPaper6.TwoWays.pairOf v w) (i, j) = vec v i * vec w j := by
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [APFSib.Place.toC, APFSib.Place.cpart, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, vec, cpart]

theorem toC_pairOf_at (v w : Num4) (x : Fin 2 × Fin 2) :
    APFSib.Place.toC (APFPaper6.TwoWays.pairOf v w) x = vec v x.1 * vec w x.2 := toC_pairOf v w x.1 x.2

theorem jweight_pairOf (v w : Num4) : jweight (APFPaper6.TwoWays.pairOf v w) = weight v * weight w := by
  simp only [jweight, APFPaper6.TwoWays.pairOf, APFPaper6.TwoWays.cmul, weight]
  ring

/-- And a mixture of each way, made a mixture of the joint, is given the Kronecker product of the two ways'
density matrices, read through the corners in row. -/
theorem rhoJ_pair (s t : Mix) (k l : Fin 4) :
    rhoJ (pairSt s t) k l = APFTarget.kron (rhoOf s) (rhoOf t) (corners.symm k) (corners.symm l) := by
  set F : Fin s.1 × Fin t.1 → ℂ := fun x =>
    (((((s.2.1 x.1).1 * (t.2.1 x.2).1 : ℚ) : ℝ) /
      (jweight (APFPaper6.TwoWays.pairOf (s.2.1 x.1).2 (t.2.1 x.2).2) : ℝ) : ℝ) : ℂ) *
      ketN (jvec (APFPaper6.TwoWays.pairOf (s.2.1 x.1).2 (t.2.1 x.2).2)) k l with hF
  have h : rhoJ (pairSt s t) k l = ∑ i : Fin (s.1 * t.1), F (finProdFinEquiv.symm i) := rfl
  rw [h, ← (finProdFinEquiv (m := s.1) (n := t.1)).sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp only [APFTarget.kron, rhoOf]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [hF]
  simp only [ketN, ket, jvec, toC_pairOf_at, jweight_pairOf, star_mul']
  push_cast
  ring

/-- So for two ways through any links, both at a place `p`, the bridge at `p` for each way and the joint make a
composite with a composite representation: each way's of rank two, the joint's of rank four, the isometry the
corners in row, and KTensor holds. -/
theorem two_ways_at_a_place_have_a_composite_representation_and_KTensor_holds
    (L : APFOne.Quarter.LinksQ) (p : V3) :
    ∃ C : APFTarget.CompositeRep (jointComposite L p), C.RA.n = 2 ∧ C.RB.n = 2 ∧ C.RAB.n = 4 ∧
      APFTarget.KTensor C := by
  let RA : APFTarget.SoundRep (bridge L p) :=
    { n := 2
      ρ := rhoOf
      e := effOf L p
      effects_pos := effects_pos L p
      states_density := states_density
      meas_sum := fun m => meas_sum L p m
      weight_trace := fun s x => weight_trace L p s x }
  let RAB : APFTarget.SoundRep (joint L p) :=
    { n := 4
      ρ := rhoJ
      e := effJ L p
      effects_pos := jeffects_pos L p
      states_density := jstates_density
      meas_sum := fun m => jmeas_sum L p m
      weight_trace := fun s x => jweight_trace L p s x }
  obtain ⟨C, hA, hB, hAB, hK⟩ := APFSib.Composite.composite_from_reindexed_kronecker (jointComposite L p)
    RA RA RAB corners (fun a b k l => effJ_pair L p a b k l)
  exact ⟨C, by rw [hA], by rw [hB], by rw [hAB], hK⟩

/-- In particular, under the tube form, at every place. -/
theorem under_the_tube_form_two_ways_at_every_place_have_a_composite_representation_and_KTensor_holds (p : V3) :
    ∃ C : APFTarget.CompositeRep (jointComposite APFOne.TubeForm.tubeFormLinks p), C.RA.n = 2 ∧ C.RB.n = 2 ∧
      C.RAB.n = 4 ∧ APFTarget.KTensor C :=
  two_ways_at_a_place_have_a_composite_representation_and_KTensor_holds _ p

end APFSib.JointBridge
