/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-29; not gated, not reviewed, not filed in the tree)
name: APFSib_the_one_worlds_raw_clean_gadget_and_x_reading_their_branch_maps_from_the_worlds_runs_sum_to_one_once_scaled_and_each_branch_has_the_turns_or_the_readings_shape
title: The one world's raw clean gadget and x-reading, checked. Each branch map, read from the world's own run, is a
 phase times a diagonal matrix (the gadget) or a row matrix (the x-reading); scaled so that the squared scale times
 the instrument's total weight is one, the operators' squares sum to one; each gadget branch sandwiches every F as a
 weight times a turn about the third axis, the weights summing to one, the turns of length one, the first a quarter
 and, from a free coin, never coming back; each x-reading branch reads every effect as a quarter of its form on the
 branch's post-vector times a reading along conj(a) b
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-29 12:37 Pacific: "Good proceed". The builder's MSG_236 (12:20): "Please
 draw the Def and the gadget's and x-reading's shape checks." The raw instruments (APFSib.WorldInst: branchMap,
 gadgetRun, gadgetRaw, xreadRun, xreadRaw, filed with this file); this seat's clean gadget file (post_same_ahead to
 post_opp_behind, diag_shape, the_four_rows_sum, ratio_unit, never_back_turn) and x-reading file (post_same_AA to
 post_opp_BB, shape_top, shape_bottom, the_eight_rows_sum_to_eight).
status: Theorems about the raw instruments as defined, through any links, with the partner's number as a parameter.
 Nothing is derived from the inputs.
statement: in words.
 1. (cpart_e1, cpart_e2, branchMap_of_post, smul_sandwich, normSq_I_pow) If at every number the carrier's two parts a
    run leaves are phi times M on the number's two parts, the run's branch map is phi times M.
 2. (smul_ct_mul_self, gadget_K0 to gadget_K3, gadgetRaw_K, gadget_complete, gadget_shape) The gadget's four branch
    maps are phases times diag(A, iB), diag(A, -iB), diag(iB, A), diag(-iB, A) for the partner's parts A, B; with
    |r|^2 times 2(|A|^2 + |B|^2) one, the operators' squares sum to one; each branch sandwiches every F as |r|^2 |a|^2
    times D(t) sandwiching F, with t iB/A, -iB/A, A/(iB), A/(-iB).
 3. (xread_K0 to xread_K7, xreadRaw_K, normSq_phase, normSq_phase1, normSq_negI, xread_complete, xread_shape) The
    x-reading's eight branch maps are phases times the rows (A, -B), (A, B) at the top and bottom and (B, A),
    (B, -A) at the top and bottom; with A and B of length one and |r|^2 an eighth, the operators' squares sum to one;
    each branch reads every effect F as 2|r|^2 times F's form on its post-vector times Py(conj(a) b).
 4. (normSq_IB, gadget_weights, gadget_w0, gadget_turns_unit, gadget_t0_free) The gadget's weights sum to one; with
    |A| = |B| the first is a quarter and every turn has length one; and if no positive power of B is a power of i
    times the same power of A, the first turn never comes back.
note: With 2 and 4 the gadget meets the turn shape hT of fragment_meets_the_step_laws (every branch ending where it
 began), and with 3 the x-reading meets the reading shape hR, once conj(A) B is real or imaginary (quarter_conj) and
 the two signs are read off. Not here: the coins at each situation and the assembly of A and sem over all situations.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheOneWorldsRawInstrumentsTheBranchMapFromTheWorldsRunsTheCleanGadgetAndTheXReadingAtAPlaceWithAPartnerHeldThere
import Theorems.Thm_APFSib_the_clean_gadget_every_branch_on_either_side_of_the_mark_through_any_links_a_unit_times_a_turn_about_the_third_axis_and_one_that_never_comes_back_from_a_free_coin
import Theorems.Thm_APFSib_the_x_reading_every_branch_through_any_links_rank_one_with_its_post_vector_a_quarter_coin_at_every_class_from_every_context_and_each_branch_reads_along_one_axis
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFSib.Steering

namespace APFSib.WorldInst
open APFBridge
open scoped Matrix

/-! ## 1. A run's branch map, from its post-numbers -/

theorem cpart_e1 : cpart true e1 = 1 ∧ cpart false e1 = 0 := by
  refine ⟨?_, ?_⟩ <;> apply Complex.ext <;> simp [cpart, e1]
theorem cpart_e2 : cpart true e2 = 0 ∧ cpart false e2 = 1 := by
  refine ⟨?_, ?_⟩ <;> apply Complex.ext <;> simp [cpart, e2]

/-- If at every number the carrier's two parts a run leaves are φ times M on the number's two parts, the run's branch
map is φ times M. -/
theorem branchMap_of_post (run : Num4 → APFPaper6.TwoWaysGrid.JField) (q1 q2 : V3) (s2 : Bool) (φ : ℂ) (M : M2)
    (H : ∀ v : Num4, ![cpart s2 (run v q1 q2).1, cpart s2 (run v q1 q2).2] = φ • (M *ᵥ ![cpart true v, cpart false v])) :
    branchMap run q1 q2 s2 = φ • M := by
  have h1 := H e1
  have h2 := H e2
  rw [cpart_e1.1, cpart_e1.2] at h1
  rw [cpart_e2.1, cpart_e2.2] at h2
  ext i j
  fin_cases i <;> fin_cases j
  · have := congrFun h1 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; simp [branchMap, this]
  · have := congrFun h2 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; simp [branchMap, this]
  · have := congrFun h1 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; simp [branchMap, this]
  · have := congrFun h2 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this; simp [branchMap, this]

theorem smul_sandwich (c : ℂ) (M N : M2) : (c • M)ᴴ * N * (c • M) = ((Complex.normSq c : ℝ) : ℂ) • (Mᴴ * N * M) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

theorem normSq_I_pow (n : ℕ) : Complex.normSq (Complex.I ^ n) = 1 := by
  rw [map_pow, Complex.normSq_I, one_pow]


/-! ## 2. The clean gadget's branch maps, completeness and shape -/

theorem smul_ct_mul_self (c : ℂ) (M : M2) : (c • M)ᴴ * (c • M) = ((Complex.normSq c : ℝ) : ℂ) • (Mᴴ * M) := by
  have h := smul_sandwich c M 1
  rwa [Matrix.mul_one, Matrix.mul_one] at h

theorem gadget_K0 (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) :
    branchMap (gadgetRun k l p w true) p (ahead k p) true = (Complex.I ^ (l p).val) • !![cpart true w, 0; 0, Complex.I * cpart false w] :=
  branchMap_of_post _ _ _ _ _ _ (fun v => (APFSib.CleanGadget.post_same_ahead k l p v w).1)

theorem gadget_K1 (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) :
    branchMap (gadgetRun k l p w true) p (behind k p) false = (Complex.I ^ (-(l (behind k p))).val) • !![cpart true w, 0; 0, -(Complex.I * cpart false w)] :=
  branchMap_of_post _ _ _ _ _ _ (fun v => (APFSib.CleanGadget.post_same_behind k l p v w).1)

theorem gadget_K2 (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) :
    branchMap (gadgetRun k l p w false) p (ahead k p) true = (Complex.I ^ (l p).val) • !![Complex.I * cpart false w, 0; 0, cpart true w] :=
  branchMap_of_post _ _ _ _ _ _ (fun v => (APFSib.CleanGadget.post_opp_ahead k l p v w).1)

theorem gadget_K3 (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) :
    branchMap (gadgetRun k l p w false) p (behind k p) false = (Complex.I ^ (-(l (behind k p))).val) • !![-(Complex.I * cpart false w), 0; 0, cpart true w] :=
  branchMap_of_post _ _ _ _ _ _ (fun v => (APFSib.CleanGadget.post_opp_behind k l p v w).1)


theorem gadgetRaw_K {S : Type} (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (s : S) :
    (gadgetRaw k l p w r s).K (0 : Fin 4) = r • branchMap (gadgetRun k l p w true) p (ahead k p) true ∧
    (gadgetRaw k l p w r s).K (1 : Fin 4) = r • branchMap (gadgetRun k l p w true) p (behind k p) false ∧
    (gadgetRaw k l p w r s).K (2 : Fin 4) = r • branchMap (gadgetRun k l p w false) p (ahead k p) true ∧
    (gadgetRaw k l p w r s).K (3 : Fin 4) = r • branchMap (gadgetRun k l p w false) p (behind k p) false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The clean gadget's operators' squares sum to one when r's squared length is one over twice the partner's weight. -/
theorem gadget_complete {S : Type} (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (s : S)
    (hr : Complex.normSq r * (2 * (Complex.normSq (cpart true w) + Complex.normSq (cpart false w))) = 1) :
    ∑ j, ((gadgetRaw k l p w r s).K j)ᴴ * (gadgetRaw k l p w r s).K j = 1 := by
  change ∑ j : Fin 4, ((gadgetRaw k l p w r s).K j)ᴴ * (gadgetRaw k l p w r s).K j = 1
  obtain ⟨e0, e1', e2', e3⟩ := gadgetRaw_K k l p w r s
  rw [Fin.sum_univ_four, e0, e1', e2', e3, gadget_K0, gadget_K1, gadget_K2, gadget_K3]
  simp only [smul_smul, smul_ct_mul_self, Complex.normSq_mul, normSq_I_pow, mul_one]
  rw [← smul_add, ← smul_add, ← smul_add, APFSib.CleanGadget.the_four_rows_sum, smul_smul, ← Complex.ofReal_mul, hr,
    Complex.ofReal_one, one_smul]

/-- Each of the clean gadget's branches sandwiches every F as a weight times a turn about the third axis sandwiching
F: the weights |r|²|A|², |r|²|A|², |r|²|B|², |r|²|B|², the turns iB/A, -iB/A, A/(iB), A/(-iB). -/
theorem gadget_shape {S : Type} (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (s : S)
    (hA : cpart true w ≠ 0) (hB : cpart false w ≠ 0) (F : M2) (j : Fin 4) :
    ((gadgetRaw k l p w r s).K j)ᴴ * F * (gadgetRaw k l p w r s).K j =
      ((Complex.normSq r * Complex.normSq (![cpart true w, cpart true w, Complex.I * cpart false w, -(Complex.I * cpart false w)] j) : ℝ) : ℂ) •
        ((D (![Complex.I * cpart false w / cpart true w, -(Complex.I * cpart false w) / cpart true w, cpart true w / (Complex.I * cpart false w), cpart true w / -(Complex.I * cpart false w)] j))ᴴ * F *
          D (![Complex.I * cpart false w / cpart true w, -(Complex.I * cpart false w) / cpart true w, cpart true w / (Complex.I * cpart false w), cpart true w / -(Complex.I * cpart false w)] j)) := by
  have hIB : Complex.I * cpart false w ≠ 0 := mul_ne_zero Complex.I_ne_zero hB
  have hnIB : -(Complex.I * cpart false w) ≠ 0 := neg_ne_zero.mpr hIB
  obtain ⟨e0, e1', e2', e3⟩ := gadgetRaw_K k l p w r s
  fin_cases j
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, e0, gadget_K0, smul_smul, APFSib.CleanGadget.diag_shape _ _ _ hA, Complex.normSq_mul, normSq_I_pow, mul_one]
    rfl
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, e1', gadget_K1, smul_smul, APFSib.CleanGadget.diag_shape _ _ _ hA, Complex.normSq_mul, normSq_I_pow, mul_one]
    rfl
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, e2', gadget_K2, smul_smul, APFSib.CleanGadget.diag_shape _ _ _ hIB, Complex.normSq_mul, normSq_I_pow, mul_one]
    rfl
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, e3, gadget_K3, smul_smul, APFSib.CleanGadget.diag_shape _ _ _ hnIB, Complex.normSq_mul, normSq_I_pow, mul_one]
    rfl


/-! ## 3. The x-reading's branch maps, completeness and shape -/

theorem xread_K0 (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) :
    branchMap (xreadRun k1 l1 k2 l2 p w true) (ahead k1 p) (ahead k2 p) true = (Complex.I ^ (l2 p).val * Complex.I ^ (l1 p).val) • !![cpart true w, -cpart false w; 0, 0] :=
  branchMap_of_post _ _ _ _ _ _ (fun v => APFSib.XReading.post_same_AA k1 k2 l1 l2 p v w)

theorem xread_K1 (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) :
    branchMap (xreadRun k1 l1 k2 l2 p w true) (ahead k1 p) (behind k2 p) false = (Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (l1 p).val) • !![cpart true w, cpart false w; 0, 0] :=
  branchMap_of_post _ _ _ _ _ _ (fun v => APFSib.XReading.post_same_AB k1 k2 l1 l2 p v w)

theorem xread_K2 (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) :
    branchMap (xreadRun k1 l1 k2 l2 p w true) (behind k1 p) (ahead k2 p) true = (Complex.I ^ (l2 p).val * Complex.I ^ (-(l1 (behind k1 p))).val) • !![0, 0; cpart true w, cpart false w] :=
  branchMap_of_post _ _ _ _ _ _ (fun v => APFSib.XReading.post_same_BA k1 k2 l1 l2 p v w)

theorem xread_K3 (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) :
    branchMap (xreadRun k1 l1 k2 l2 p w true) (behind k1 p) (behind k2 p) false = (Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (-(l1 (behind k1 p))).val) • !![0, 0; cpart true w, -cpart false w] :=
  branchMap_of_post _ _ _ _ _ _ (fun v => APFSib.XReading.post_same_BB k1 k2 l1 l2 p v w)

theorem xread_K4 (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) :
    branchMap (xreadRun k1 l1 k2 l2 p w false) (ahead k1 p) (ahead k2 p) true = (Complex.I ^ (l2 p).val * Complex.I ^ (l1 p).val * Complex.I) • !![cpart false w, cpart true w; 0, 0] :=
  branchMap_of_post _ _ _ _ _ _ (fun v => APFSib.XReading.post_opp_AA k1 k2 l1 l2 p v w)

theorem xread_K5 (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) :
    branchMap (xreadRun k1 l1 k2 l2 p w false) (ahead k1 p) (behind k2 p) false = (Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (l1 p).val * -Complex.I) • !![cpart false w, -cpart true w; 0, 0] :=
  branchMap_of_post _ _ _ _ _ _ (fun v => APFSib.XReading.post_opp_AB k1 k2 l1 l2 p v w)

theorem xread_K6 (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) :
    branchMap (xreadRun k1 l1 k2 l2 p w false) (behind k1 p) (ahead k2 p) true = (Complex.I ^ (l2 p).val * Complex.I ^ (-(l1 (behind k1 p))).val * Complex.I) • !![0, 0; cpart false w, -cpart true w] :=
  branchMap_of_post _ _ _ _ _ _ (fun v => APFSib.XReading.post_opp_BA k1 k2 l1 l2 p v w)

theorem xread_K7 (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) :
    branchMap (xreadRun k1 l1 k2 l2 p w false) (behind k1 p) (behind k2 p) false = (Complex.I ^ (-(l2 (behind k2 p))).val * Complex.I ^ (-(l1 (behind k1 p))).val * -Complex.I) • !![0, 0; cpart false w, cpart true w] :=
  branchMap_of_post _ _ _ _ _ _ (fun v => APFSib.XReading.post_opp_BB k1 k2 l1 l2 p v w)

theorem xreadRaw_K {S : Type} (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (nxt : V3 → S) :
    (xreadRaw k1 l1 k2 l2 p w r nxt).K (0 : Fin 8) = r • branchMap (xreadRun k1 l1 k2 l2 p w true) (ahead k1 p) (ahead k2 p) true ∧
    (xreadRaw k1 l1 k2 l2 p w r nxt).K (1 : Fin 8) = r • branchMap (xreadRun k1 l1 k2 l2 p w true) (ahead k1 p) (behind k2 p) false ∧
    (xreadRaw k1 l1 k2 l2 p w r nxt).K (2 : Fin 8) = r • branchMap (xreadRun k1 l1 k2 l2 p w true) (behind k1 p) (ahead k2 p) true ∧
    (xreadRaw k1 l1 k2 l2 p w r nxt).K (3 : Fin 8) = r • branchMap (xreadRun k1 l1 k2 l2 p w true) (behind k1 p) (behind k2 p) false ∧
    (xreadRaw k1 l1 k2 l2 p w r nxt).K (4 : Fin 8) = r • branchMap (xreadRun k1 l1 k2 l2 p w false) (ahead k1 p) (ahead k2 p) true ∧
    (xreadRaw k1 l1 k2 l2 p w r nxt).K (5 : Fin 8) = r • branchMap (xreadRun k1 l1 k2 l2 p w false) (ahead k1 p) (behind k2 p) false ∧
    (xreadRaw k1 l1 k2 l2 p w r nxt).K (6 : Fin 8) = r • branchMap (xreadRun k1 l1 k2 l2 p w false) (behind k1 p) (ahead k2 p) true ∧
    (xreadRaw k1 l1 k2 l2 p w r nxt).K (7 : Fin 8) = r • branchMap (xreadRun k1 l1 k2 l2 p w false) (behind k1 p) (behind k2 p) false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem normSq_phase (a b : ℕ) (c : ℂ) (hc : Complex.normSq c = 1) :
    Complex.normSq (Complex.I ^ a * Complex.I ^ b * c) = 1 := by
  rw [Complex.normSq_mul, Complex.normSq_mul, normSq_I_pow, normSq_I_pow, hc, one_mul, one_mul]

theorem normSq_phase1 (a b : ℕ) : Complex.normSq (Complex.I ^ a * Complex.I ^ b) = 1 := by
  rw [Complex.normSq_mul, normSq_I_pow, normSq_I_pow, one_mul]

theorem normSq_negI : Complex.normSq (-Complex.I) = 1 := by rw [Complex.normSq_neg, Complex.normSq_I]

/-- The x-reading's operators' squares sum to one when r's squared length is an eighth and the partner's parts have
length one. -/
theorem xread_complete {S : Type} (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (nxt : V3 → S)
    (hA : Complex.normSq (cpart true w) = 1) (hB : Complex.normSq (cpart false w) = 1) (hr : Complex.normSq r * 8 = 1) :
    ∑ j, ((xreadRaw k1 l1 k2 l2 p w r nxt).K j)ᴴ * (xreadRaw k1 l1 k2 l2 p w r nxt).K j = 1 := by
  change ∑ j : Fin 8, ((xreadRaw k1 l1 k2 l2 p w r nxt).K j)ᴴ * (xreadRaw k1 l1 k2 l2 p w r nxt).K j = 1
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := xreadRaw_K k1 k2 l1 l2 p w r nxt
  rw [Fin.sum_univ_eight, h0, h1, h2, h3, h4, h5, h6, h7]
  rw [xread_K0, xread_K1, xread_K2, xread_K3, xread_K4, xread_K5, xread_K6, xread_K7]
  simp only [smul_smul, smul_ct_mul_self, Complex.normSq_mul, normSq_I_pow, normSq_negI, Complex.normSq_I, mul_one]
  have h8 := APFSib.XReading.the_eight_rows_sum_to_eight (cpart true w) (cpart false w) hA hB
  rw [show ((Complex.normSq r : ℝ) : ℂ) • ((!![cpart true w, -cpart false w; 0, 0])ᴴ * !![cpart true w, -cpart false w; 0, 0]) + ((Complex.normSq r : ℝ) : ℂ) • ((!![cpart true w, cpart false w; 0, 0])ᴴ * !![cpart true w, cpart false w; 0, 0]) + ((Complex.normSq r : ℝ) : ℂ) • ((!![0, 0; cpart true w, cpart false w])ᴴ * !![0, 0; cpart true w, cpart false w]) + ((Complex.normSq r : ℝ) : ℂ) • ((!![0, 0; cpart true w, -cpart false w])ᴴ * !![0, 0; cpart true w, -cpart false w]) + ((Complex.normSq r : ℝ) : ℂ) • ((!![cpart false w, cpart true w; 0, 0])ᴴ * !![cpart false w, cpart true w; 0, 0]) + ((Complex.normSq r : ℝ) : ℂ) • ((!![cpart false w, -cpart true w; 0, 0])ᴴ * !![cpart false w, -cpart true w; 0, 0]) + ((Complex.normSq r : ℝ) : ℂ) • ((!![0, 0; cpart false w, -cpart true w])ᴴ * !![0, 0; cpart false w, -cpart true w]) + ((Complex.normSq r : ℝ) : ℂ) • ((!![0, 0; cpart false w, cpart true w])ᴴ * !![0, 0; cpart false w, cpart true w]) =
      ((Complex.normSq r : ℝ) : ℂ) • (((!![cpart true w, -cpart false w; 0, 0])ᴴ * !![cpart true w, -cpart false w; 0, 0] + (!![cpart true w, cpart false w; 0, 0])ᴴ * !![cpart true w, cpart false w; 0, 0] + (!![0, 0; cpart true w, cpart false w])ᴴ * !![0, 0; cpart true w, cpart false w] + (!![0, 0; cpart true w, -cpart false w])ᴴ * !![0, 0; cpart true w, -cpart false w]) + ((!![cpart false w, cpart true w; 0, 0])ᴴ * !![cpart false w, cpart true w; 0, 0] + (!![cpart false w, -cpart true w; 0, 0])ᴴ * !![cpart false w, -cpart true w; 0, 0] + (!![0, 0; cpart false w, -cpart true w])ᴴ * !![0, 0; cpart false w, -cpart true w] + (!![0, 0; cpart false w, cpart true w])ᴴ * !![0, 0; cpart false w, cpart true w])) by
    simp only [smul_add]; abel]
  rw [h8, smul_smul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, hr, Complex.ofReal_one, one_smul]

/-- Each of the x-reading's branches reads every effect F as twice |r|² times F's form on its post-vector, times a
reading Py along conj(a) b for its row (a, b). -/
theorem xread_shape {S : Type} (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (nxt : V3 → S)
    (hA : Complex.normSq (cpart true w) = 1) (hB : Complex.normSq (cpart false w) = 1) (F : M2) (hF : PCf F) (j : Fin 8) :
    ((xreadRaw k1 l1 k2 l2 p w r nxt).K j)ᴴ * F * (xreadRaw k1 l1 k2 l2 p w r nxt).K j =
      ((2 * Complex.normSq r * (form F (![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 0], ![1, 0], ![0, 1], ![0, 1]] j)).re : ℝ) : ℂ) •
        Py (![star (cpart true w) * (-cpart false w), star (cpart true w) * (cpart false w), star (cpart true w) * (cpart false w), star (cpart true w) * (-cpart false w), star (cpart false w) * (cpart true w), star (cpart false w) * (-cpart true w), star (cpart false w) * (-cpart true w), star (cpart false w) * (cpart true w)] j) := by
  have hnA : Complex.normSq (-(cpart true w)) = 1 := by rw [Complex.normSq_neg, hA]
  have hnB : Complex.normSq (-(cpart false w)) = 1 := by rw [Complex.normSq_neg, hB]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := xreadRaw_K k1 k2 l1 l2 p w r nxt
  fin_cases j

  · rw [show ((⟨0, by decide⟩ : Fin 8)) = 0 from rfl, h0, xread_K0, smul_smul,
      APFSib.XReading.shape_top _ _ _ hA hnB F hF, Complex.normSq_mul, normSq_phase1 _ _, mul_one]
    rfl
  · rw [show ((⟨1, by decide⟩ : Fin 8)) = 1 from rfl, h1, xread_K1, smul_smul,
      APFSib.XReading.shape_top _ _ _ hA hB F hF, Complex.normSq_mul, normSq_phase1 _ _, mul_one]
    rfl
  · rw [show ((⟨2, by decide⟩ : Fin 8)) = 2 from rfl, h2, xread_K2, smul_smul,
      APFSib.XReading.shape_bottom _ _ _ hA hB F hF, Complex.normSq_mul, normSq_phase1 _ _, mul_one]
    rfl
  · rw [show ((⟨3, by decide⟩ : Fin 8)) = 3 from rfl, h3, xread_K3, smul_smul,
      APFSib.XReading.shape_bottom _ _ _ hA hnB F hF, Complex.normSq_mul, normSq_phase1 _ _, mul_one]
    rfl
  · rw [show ((⟨4, by decide⟩ : Fin 8)) = 4 from rfl, h4, xread_K4, smul_smul,
      APFSib.XReading.shape_top _ _ _ hB hA F hF, Complex.normSq_mul, normSq_phase _ _ _ Complex.normSq_I, mul_one]
    rfl
  · rw [show ((⟨5, by decide⟩ : Fin 8)) = 5 from rfl, h5, xread_K5, smul_smul,
      APFSib.XReading.shape_top _ _ _ hB hnA F hF, Complex.normSq_mul, normSq_phase _ _ _ normSq_negI, mul_one]
    rfl
  · rw [show ((⟨6, by decide⟩ : Fin 8)) = 6 from rfl, h6, xread_K6, smul_smul,
      APFSib.XReading.shape_bottom _ _ _ hB hnA F hF, Complex.normSq_mul, normSq_phase _ _ _ Complex.normSq_I, mul_one]
    rfl
  · rw [show ((⟨7, by decide⟩ : Fin 8)) = 7 from rfl, h7, xread_K7, smul_smul,
      APFSib.XReading.shape_bottom _ _ _ hB hA F hF, Complex.normSq_mul, normSq_phase _ _ _ normSq_negI, mul_one]
    rfl

/-! ## 4. The clean gadget's weights and turns, for the turn law -/

theorem normSq_IB (b : ℂ) : Complex.normSq (Complex.I * b) = Complex.normSq b := by
  rw [Complex.normSq_mul, Complex.normSq_I, one_mul]

/-- The four weights sum to one. -/
theorem gadget_weights (w : Num4) (r : ℂ)
    (hr : Complex.normSq r * (2 * (Complex.normSq (cpart true w) + Complex.normSq (cpart false w))) = 1) :
    ∑ j : Fin 4, Complex.normSq r * Complex.normSq (![cpart true w, cpart true w, Complex.I * cpart false w, -(Complex.I * cpart false w)] j) = 1 := by
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Complex.normSq_neg, normSq_IB]
  linarith

/-- With the partner's parts of one length, the first branch's weight is a quarter. -/
theorem gadget_w0 (w : Num4) (r : ℂ) (hAB : Complex.normSq (cpart true w) = Complex.normSq (cpart false w))
    (hr : Complex.normSq r * (2 * (Complex.normSq (cpart true w) + Complex.normSq (cpart false w))) = 1) :
    Complex.normSq r * Complex.normSq (![cpart true w, cpart true w, Complex.I * cpart false w, -(Complex.I * cpart false w)] 0) = 1 / 4 := by
  simp only [Matrix.cons_val_zero]
  rw [← hAB] at hr
  linarith

/-- With the partner's parts of one length and not nought, every turn has length one. -/
theorem gadget_turns_unit (w : Num4) (hA : cpart true w ≠ 0) (hB : cpart false w ≠ 0)
    (hAB : Complex.normSq (cpart true w) = Complex.normSq (cpart false w)) (j : Fin 4) :
    ‖![Complex.I * cpart false w / cpart true w, -(Complex.I * cpart false w) / cpart true w, cpart true w / (Complex.I * cpart false w), cpart true w / -(Complex.I * cpart false w)] j‖ = 1 := by
  have hIB : Complex.I * cpart false w ≠ 0 := mul_ne_zero Complex.I_ne_zero hB
  have hnIB : -(Complex.I * cpart false w) ≠ 0 := neg_ne_zero.mpr hIB
  fin_cases j
  · exact APFSib.CleanGadget.ratio_unit _ _ hA (by rw [normSq_IB, hAB])
  · exact APFSib.CleanGadget.ratio_unit _ _ hA (by rw [Complex.normSq_neg, normSq_IB, hAB])
  · exact APFSib.CleanGadget.ratio_unit _ _ hIB (by rw [normSq_IB, hAB])
  · exact APFSib.CleanGadget.ratio_unit _ _ hnIB (by rw [Complex.normSq_neg, normSq_IB, hAB])

/-- From a free coin, the first branch's turn never comes back. -/
theorem gadget_t0_free (w : Num4) (hA : cpart true w ≠ 0)
    (hfree : ∀ n : ℕ, 0 < n → ∀ m : ℕ, (cpart false w) ^ n ≠ Complex.I ^ m * (cpart true w) ^ n) :
    ∀ m : ℕ, 0 < m → (![Complex.I * cpart false w / cpart true w, -(Complex.I * cpart false w) / cpart true w, cpart true w / (Complex.I * cpart false w), cpart true w / -(Complex.I * cpart false w)] 0) ^ m ≠ 1 := by
  intro m hm
  have h := APFSib.CleanGadget.never_back_turn (cpart true w) (cpart false w) hA hfree 1 m hm
  simpa only [Matrix.cons_val_zero, pow_one] using h

end APFSib.WorldInst
