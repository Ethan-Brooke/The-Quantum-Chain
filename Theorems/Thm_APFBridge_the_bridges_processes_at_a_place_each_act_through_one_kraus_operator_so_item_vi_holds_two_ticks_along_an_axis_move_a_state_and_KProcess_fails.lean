/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFBridge_the_bridges_processes_at_a_place_each_act_through_one_kraus_operator_so_item_vi_holds_two_ticks_along_an_axis_move_a_state_and_KProcess_fails
title: Item (vi) at a place. Every list that brings each number held at a place back to it, up to one scale, acts on the bridge's mixtures through one Kraus operator; so the bridge at every place, through any links, meets items (i) to (iv) and (vi) on a carrier of rank two, with one rank for all places. Two ticks along one axis is such a list at every place, for any links, and it moves a state. No process acts as the family that keeps a matrix's diagonal, so this representation does not meet KProcess
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 15:46 Pacific: "good proceed" (to item (vi), processes, next in
 Amendment F). Row 104's ProcessRep. The bridge of pass 282 and its theorem file (cpart_run, normSq_vec,
 re_star_mul_self, items (i) to (iv)). The polarization step is the one of row_sums there, for any finite index.
status: Every statement is about the SUPPLIED one world, one way, through any links, read by the bridge and its
 processes as typed beside this file. Nothing is derived from the inputs. A process is read back at its own place
 only; what a list leaves elsewhere is not read. For two ticks along an axis, half of the weight returns to the
 place; by the share-out of pass 282 the other half is left two places away along the axis, and is not read here.
 KProcess, as row 104 types it, is shown to fail for this representation and these processes; nothing is said of
 other readings of it.
statement: in words.
 1. From v held at p alone, what a list leaves at p has the two complex parts given by the list's matrix at p times
    v's two parts.
 2. Polarization: if, for every v, the squared lengths of f·A + b·B summed over a finite index are c times the
    weight of v, then the outer products of the rows (A, B) summed over it are c times one.
 3. So if a list brings every number held at p back to p with c times its weight, its matrix times its adjoint is
    c times one. That matrix scaled by one over the square root of c is a Kraus operator summing to one, and the
    process acts on every mixture's matrix through it.
 4. So every process of the bridge at p acts through one Kraus operator, and the bridge at every place, through any
    links, meets items (i) to (iv) and (vi) on a carrier of rank two, with one rank for all places.
 5. A tick reads, at each place, the parts from the place behind and the place ahead, turned by the links and
    relayed. So two ticks along one axis, through any links, leave at p from v held there alone the two parts
    i·f + b and f + i·b. The links' turns going out and coming back cancel.
 6. So two ticks along one axis bring every number back to its place with twice its weight, and their matrix is
    the one with i on the diagonal and 1 off it.
 7. So at every place, for any links, some process moves a state: two ticks along the first axis send the pure state
    of the part with the axis to one with a half in its second corner.
 8. In particular under the tube form.
 9. The family of the two corner projections sums to one. Every process sends a mixture of one number to a
    mixture of one number, whose matrix has a product of its off corners equal to the product of its corners. The
    family sends the state of the number with both parts one to the matrix with a half in each corner and nought
    off them, which is not of that kind. So no process acts as that family, and this representation of the bridge
    does not meet KProcess.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Item (vi) holds for any links; the
 tube form is not needed for it. Nothing here says a weight is a probability.
-/
import Definitions.Def_APFBridge_TheProcessesAtAPlaceWordsThatBringEveryNumberHeldThereBackToItUpToOneScaleActingOnMixtures
import Mathlib.Analysis.Real.Sqrt
import Theorems.Thm_APFBridge_one_way_at_a_place_through_any_links_meets_Paper_5s_sound_target_items_i_to_iv_on_a_carrier_of_rank_two_and_one_rank_serves_every_place

set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.Links

namespace APFBridge

theorem vec_ret (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p : V3) (v : Num4) (i : Fin 2) :
    vec (APFOne.Mirror.runThrough L l (APFPaper6.MarkGrid.onlyAt p v) p) i =
      vec v 0 * retMat L l p i 0 + vec v 1 * retMat L l p i 1 := by
  fin_cases i
  · exact cpart_run L l p p true v
  · exact cpart_run L l p p false v

theorem polar {ι : Type} [Fintype ι] (A B : ι → ℂ) (c : ℝ)
    (hq : ∀ v : Num4, ∑ o, Complex.normSq (vec v 0 * A o + vec v 1 * B o) = c * (weight v : ℝ)) (i j : Fin 2) :
    ∑ o, outer ![A o, B o] i j = (c : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  have h0 : ∑ o, Complex.normSq (A o) = c := by
    have h := hq e1
    rw [vec_zero, vec_one] at h
    simpa [e1, weight] using h
  have h1 : ∑ o, Complex.normSq (B o) = c := by
    have h := hq e2
    rw [vec_zero, vec_one] at h
    simpa [e2, weight] using h
  have h2 : ∑ o, Complex.normSq (A o + B o) = 2 * c := by
    have h := hq ⟨1, 0, 1, 0⟩
    rw [vec_zero, vec_one] at h
    simp [weight] at h
    linarith
  have h3 : ∑ o, Complex.normSq (A o + Complex.I * B o) = 2 * c := by
    have h := hq ⟨1, 0, 0, 1⟩
    rw [vec_zero, vec_one] at h
    simp [weight] at h
    linarith
  have sre : ∑ o, ((A o).re * (B o).re + (A o).im * (B o).im) = 0 := by
    have e : ∀ o, Complex.normSq (A o + B o) = Complex.normSq (A o) + Complex.normSq (B o) +
        2 * ((A o).re * (B o).re + (A o).im * (B o).im) := by
      intro o; simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
    rw [Finset.sum_congr rfl (fun o _ => e o), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, h0, h1] at h2
    linarith
  have sim : ∑ o, ((A o).re * (B o).im - (A o).im * (B o).re) = 0 := by
    have e : ∀ o, Complex.normSq (A o + Complex.I * B o) = Complex.normSq (A o) + Complex.normSq (B o) -
        2 * ((A o).re * (B o).im - (A o).im * (B o).re) := by
      intro o; simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]; ring
    rw [Finset.sum_congr rfl (fun o _ => e o), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, h0, h1] at h3
    linarith
  have cm : ∀ o, (star (A o) * B o).re = (A o).re * (B o).re + (A o).im * (B o).im := by
    intro o; rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have cmi : ∀ o, (star (A o) * B o).im = (A o).re * (B o).im - (A o).im * (B o).re := by
    intro o; rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have dm : ∀ o, (star (B o) * A o).re = (A o).re * (B o).re + (A o).im * (B o).im := by
    intro o; rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have dmi : ∀ o, (star (B o) * A o).im = -((A o).re * (B o).im - (A o).im * (B o).re) := by
    intro o; rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have selfi : ∀ w : ℂ, (star w * w).im = 0 := by
    intro w; rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  fin_cases i <;> fin_cases j
  · show ∑ o, star (A o) * A o = (c : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    rw [Matrix.one_apply_eq, mul_one]
    apply Complex.ext
    · rw [Complex.re_sum, Complex.ofReal_re, ← h0]
      exact Finset.sum_congr rfl (fun o _ => re_star_mul_self (A o))
    · rw [Complex.im_sum, Complex.ofReal_im]
      exact Finset.sum_eq_zero (fun o _ => selfi (A o))
  · show ∑ o, star (A o) * B o = (c : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    rw [Matrix.one_apply_ne (by decide), mul_zero]
    apply Complex.ext
    · rw [Complex.re_sum, Complex.zero_re, ← sre]
      exact Finset.sum_congr rfl (fun o _ => cm o)
    · rw [Complex.im_sum, Complex.zero_im, ← sim]
      exact Finset.sum_congr rfl (fun o _ => cmi o)
  · show ∑ o, star (B o) * A o = (c : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    rw [Matrix.one_apply_ne (by decide), mul_zero]
    apply Complex.ext
    · rw [Complex.re_sum, Complex.zero_re, ← sre]
      exact Finset.sum_congr rfl (fun o _ => dm o)
    · rw [Complex.im_sum, Complex.zero_im, Finset.sum_congr rfl (fun o _ => dmi o), Finset.sum_neg_distrib,
        sim, neg_zero]
  · show ∑ o, star (B o) * B o = (c : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    rw [Matrix.one_apply_eq, mul_one]
    apply Complex.ext
    · rw [Complex.re_sum, Complex.ofReal_re, ← h1]
      exact Finset.sum_congr rfl (fun o _ => re_star_mul_self (B o))
    · rw [Complex.im_sum, Complex.ofReal_im]
      exact Finset.sum_eq_zero (fun o _ => selfi (B o))

theorem ret_iso (L : APFOne.Quarter.LinksQ) (l : List APFOne.Mirror.OneStep) (p : V3) (c : ℤ)
    (hc : ∀ v : Num4, weight (APFOne.Mirror.runThrough L l (APFPaper6.MarkGrid.onlyAt p v) p) = c * weight v)
    (i j : Fin 2) :
    (APFTarget.ct (retMat L l p) * retMat L l p) i j = (((c : ℝ)) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  have hq : ∀ v : Num4, ∑ o : Fin 2, Complex.normSq (vec v 0 * retMat L l p o 0 + vec v 1 * retMat L l p o 1) =
      (c : ℝ) * (weight v : ℝ) := by
    intro v
    have h := normSq_vec (APFOne.Mirror.runThrough L l (APFPaper6.MarkGrid.onlyAt p v) p)
    rw [hc v, vec_ret, vec_ret] at h
    push_cast at h
    rw [Fin.sum_univ_two, h]
  have h := polar (fun o => retMat L l p o 0) (fun o => retMat L l p o 1) (c : ℝ) hq i j
  rw [Matrix.mul_apply, ← h]
  apply Finset.sum_congr rfl
  intro o _
  have hv : (![retMat L l p o 0, retMat L l p o 1] : Fin 2 → ℂ) = retMat L l p o := by
    funext t; fin_cases t <;> rfl
  show star (retMat L l p o i) * retMat L l p o j = outer ![retMat L l p o 0, retMat L l p o 1] i j
  rw [hv]
  rfl

theorem kraus_one (M : Matrix (Fin 2) (Fin 2) ℂ) (c : ℤ) (hc : 0 < c)
    (hM : ∀ i j, (APFTarget.ct M * M) i j = (((c : ℝ)) : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) :
    APFTarget.ct (Matrix.of fun i j => (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * M i j) *
      Matrix.of (fun i j => (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * M i j) = 1 := by
  set a : ℝ := (Real.sqrt (c : ℝ))⁻¹ with ha
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have haa : a * a * (c : ℝ) = 1 := by
    rw [ha, ← mul_inv, Real.mul_self_sqrt hc'.le, inv_mul_cancel₀ hc'.ne']
  ext i j
  have h := hM i j
  rw [Matrix.mul_apply] at h ⊢
  have e : ∀ o, APFTarget.ct (Matrix.of fun i j => ((a : ℝ) : ℂ) * M i j) i o *
      (Matrix.of (fun i j => ((a : ℝ) : ℂ) * M i j)) o j =
      ((a * a : ℝ) : ℂ) * (APFTarget.ct M i o * M o j) := by
    intro o
    simp only [APFTarget.ct, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [Finset.sum_congr rfl (fun o _ => e o), ← Finset.mul_sum, h, ← mul_assoc]
  rw [show ((a * a : ℝ) : ℂ) * ((c : ℝ) : ℂ) = 1 by exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) haa, one_mul]

theorem rho_ret (L : APFOne.Quarter.LinksQ) (p : V3) (l : Ret L p) (c : ℤ) (hc : 0 < c)
    (h : ∀ v : Num4, weight (APFOne.Mirror.runThrough L l.1 (APFPaper6.MarkGrid.onlyAt p v) p) = c * weight v)
    (s : Mix) :
    rhoOf (retAct L p l s) =
      Matrix.of (fun i j => (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * retMat L l.1 p i j) * rhoOf s *
        APFTarget.ct (Matrix.of fun i j => (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * retMat L l.1 p i j) := by
  set a : ℝ := (Real.sqrt (c : ℝ))⁻¹ with ha
  set M := retMat L l.1 p with hMdef
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have haa : a * a * (c : ℝ) = 1 := by
    rw [ha, ← mul_inv, Real.mul_self_sqrt hc'.le, inv_mul_cancel₀ hc'.ne']
  ext i j
  have hl : rhoOf (retAct L p l s) i j = ∑ k : Fin s.1,
      ((((s.2.1 k).1 : ℝ) / (weight (APFOne.Mirror.runThrough L l.1
        (APFPaper6.MarkGrid.onlyAt p (s.2.1 k).2) p) : ℝ) : ℝ) : ℂ) *
      ket (vec (APFOne.Mirror.runThrough L l.1 (APFPaper6.MarkGrid.onlyAt p (s.2.1 k).2) p)) i j := rfl
  rw [hl]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, APFTarget.ct, Matrix.of_apply]
  simp only [rhoOf, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  set q : ℚ := (s.2.1 k).1
  set v : Num4 := (s.2.1 k).2
  have hw := h v
  have hwv : (weight v : ℝ) ≠ 0 := by exact_mod_cast (s.2.2.1 k).2
  rw [hw]
  simp only [ket, vec_ret L l.1 p v]
  have hcoef : ((((q : ℝ) / (((c * weight v : ℤ)) : ℝ) : ℝ)) : ℂ) =
      ((a : ℝ) : ℂ) * ((a : ℝ) : ℂ) * ((((q : ℝ) / (weight v : ℝ) : ℝ)) : ℂ) := by
    have : (q : ℝ) / (((c * weight v : ℤ)) : ℝ) = a * a * ((q : ℝ) / (weight v : ℝ)) := by
      push_cast
      rw [eq_inv_of_mul_eq_one_left haa, mul_comm (c : ℝ), ← div_div, inv_mul_eq_div]
    rw [this]; push_cast; ring
  rw [hcoef]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

theorem every_process_acts_through_one_kraus_operator (L : APFOne.Quarter.LinksQ) (p : V3) (l : Ret L p) :
    ∃ (r : ℕ) (K : Fin r → Matrix (Fin 2) (Fin 2) ℂ),
      (∑ i, APFTarget.ct (K i) * K i) = 1 ∧ ∀ s : Mix, rhoOf (retAct L p l s) = ∑ i, K i * rhoOf s * APFTarget.ct (K i) := by
  obtain ⟨c, hc, h⟩ := l.2
  refine ⟨1, fun _ => Matrix.of (fun i j => (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * retMat L l.1 p i j), ?_, ?_⟩
  · rw [Fin.sum_univ_one]
    exact kraus_one (retMat L l.1 p) c hc (ret_iso L l.1 p c h)
  · intro s
    rw [Fin.sum_univ_one]
    exact rho_ret L p l c hc h s

theorem the_bridge_at_a_place_meets_items_i_to_iv_and_vi (L : APFOne.Quarter.LinksQ) (p : V3) :
    ∃ R : APFTarget.SoundRep (bridge L p), R.n = 2 ∧ APFTarget.ProcessRep R (procs L p) :=
  ⟨{ n := 2
     ρ := rhoOf
     e := effOf L p
     effects_pos := effects_pos L p
     states_density := states_density
     meas_sum := fun m => meas_sum L p m
     weight_trace := fun s x => weight_trace L p s x },
   rfl, fun l => every_process_acts_through_one_kraus_operator L p l⟩

theorem cpart_iPow (s : Bool) (n : ZMod 4) (X : Num4) : cpart s (iPow n X) = Complex.I ^ n.val * cpart s X := by
  unfold iPow
  induction n.val with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', cpart_iTurn, ih, pow_succ]; ring

theorem cpart_relay_true (X : Num4) :
    cpart true (APFPaper6.MarkWorld.relay X) = cpart true X + Complex.I * cpart false X := by
  apply Complex.ext
  · simp [cpart, APFPaper6.MarkWorld.relay]; ring
  · simp [cpart, APFPaper6.MarkWorld.relay]

theorem cpart_relay_false (X : Num4) :
    cpart false (APFPaper6.MarkWorld.relay X) = cpart true X - Complex.I * cpart false X := by
  apply Complex.ext
  · simp [cpart, APFPaper6.MarkWorld.relay]
  · simp [cpart, APFPaper6.MarkWorld.relay]

theorem cpart_tick_true (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) (p : V3) :
    cpart true (tickThrough k lnk ψ p) = Complex.I ^ (lnk (APFPaper6.MarkGrid.behind k p)).val *
      (cpart true (ψ (APFPaper6.MarkGrid.behind k p)) + Complex.I * cpart false (ψ (APFPaper6.MarkGrid.behind k p))) := by
  show cpart true (iPow _ (APFPaper6.MarkWorld.relay _)) = _
  rw [cpart_iPow, cpart_relay_true]

theorem cpart_tick_false (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) (p : V3) :
    cpart false (tickThrough k lnk ψ p) = Complex.I ^ (-(lnk p)).val *
      (cpart true (ψ (APFPaper6.MarkGrid.ahead k p)) - Complex.I * cpart false (ψ (APFPaper6.MarkGrid.ahead k p))) := by
  show cpart false (iPow _ (APFPaper6.MarkWorld.relay _)) = _
  rw [cpart_iPow, cpart_relay_false]

theorem ipow_neg (n : ZMod 4) : Complex.I ^ n.val * Complex.I ^ (-n).val = 1 := by
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  have hl : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
  rcases hl n with rfl | rfl | rfl | rfl
  · have e1 : (0 : ZMod 4).val = 0 := by decide
    have e2 : (-(0 : ZMod 4)).val = 0 := by decide
    rw [e1, e2]; simp
  · have e1 : (1 : ZMod 4).val = 1 := by decide
    have e2 : (-(1 : ZMod 4)).val = 3 := by decide
    rw [e1, e2, ← pow_add]; exact hI4
  · have e1 : (2 : ZMod 4).val = 2 := by decide
    have e2 : (-(2 : ZMod 4)).val = 2 := by decide
    rw [e1, e2, ← pow_add]; exact hI4
  · have e1 : (3 : ZMod 4).val = 3 := by decide
    have e2 : (-(3 : ZMod 4)).val = 1 := by decide
    rw [e1, e2, ← pow_add]; exact hI4

theorem cpart_nought (s : Bool) : cpart s ⟨0, 0, 0, 0⟩ = 0 := by
  cases s <;> apply Complex.ext <;> simp [cpart]

theorem ahead_of_behind (k : Fin 3) (p : V3) : APFPaper6.MarkGrid.ahead k (APFPaper6.MarkGrid.behind k p) = p := by
  fin_cases k <;> simp [APFPaper6.MarkGrid.ahead, APFPaper6.MarkGrid.behind]

theorem behind_of_ahead (k : Fin 3) (p : V3) : APFPaper6.MarkGrid.behind k (APFPaper6.MarkGrid.ahead k p) = p := by
  fin_cases k <;> simp [APFPaper6.MarkGrid.ahead, APFPaper6.MarkGrid.behind]

theorem behind_twice_ne (k : Fin 3) (p : V3) :
    APFPaper6.MarkGrid.behind k (APFPaper6.MarkGrid.behind k p) ≠ p := by
  intro h
  fin_cases k <;> simp [APFPaper6.MarkGrid.behind, V3.ext_iff] at h <;> omega

theorem ahead_twice_ne (k : Fin 3) (p : V3) :
    APFPaper6.MarkGrid.ahead k (APFPaper6.MarkGrid.ahead k p) ≠ p := by
  intro h
  fin_cases k <;> simp [APFPaper6.MarkGrid.ahead, V3.ext_iff] at h <;> omega

theorem two_ticks_true (L : APFOne.Quarter.LinksQ) (p : V3) (k : Fin 3) (v : Num4) :
    cpart true (APFOne.Mirror.runThrough L [.tick k, .tick k] (APFPaper6.MarkGrid.onlyAt p v) p) =
      Complex.I * cpart true v + cpart false v := by
  show cpart true (tickThrough k (L k) (tickThrough k (L k) (APFPaper6.MarkGrid.onlyAt p v)) p) = _
  rw [cpart_tick_true, cpart_tick_true, cpart_tick_false, ahead_of_behind]
  simp only [APFPaper6.MarkGrid.onlyAt, ↓reduceIte, if_neg (behind_twice_ne k p), cpart_nought]
  linear_combination (Complex.I * (cpart true v - Complex.I * cpart false v)) * ipow_neg (L k (APFPaper6.MarkGrid.behind k p)) - cpart false v * Complex.I_sq

theorem two_ticks_false (L : APFOne.Quarter.LinksQ) (p : V3) (k : Fin 3) (v : Num4) :
    cpart false (APFOne.Mirror.runThrough L [.tick k, .tick k] (APFPaper6.MarkGrid.onlyAt p v) p) =
      cpart true v + Complex.I * cpart false v := by
  show cpart false (tickThrough k (L k) (tickThrough k (L k) (APFPaper6.MarkGrid.onlyAt p v)) p) = _
  rw [cpart_tick_false, cpart_tick_true, cpart_tick_false, behind_of_ahead]
  simp only [APFPaper6.MarkGrid.onlyAt, ↓reduceIte, if_neg (ahead_twice_ne k p), cpart_nought]
  linear_combination (cpart true v + Complex.I * cpart false v) * ipow_neg (L k p)

theorem two_ticks_weight (L : APFOne.Quarter.LinksQ) (p : V3) (k : Fin 3) (v : Num4) :
    weight (APFOne.Mirror.runThrough L [.tick k, .tick k] (APFPaper6.MarkGrid.onlyAt p v) p) = 2 * weight v := by
  have h := normSq_vec (APFOne.Mirror.runThrough L [.tick k, .tick k] (APFPaper6.MarkGrid.onlyAt p v) p)
  have h' := normSq_vec v
  have e0 : vec (APFOne.Mirror.runThrough L [.tick k, .tick k] (APFPaper6.MarkGrid.onlyAt p v) p) 0 =
      Complex.I * vec v 0 + vec v 1 := two_ticks_true L p k v
  have e1 : vec (APFOne.Mirror.runThrough L [.tick k, .tick k] (APFPaper6.MarkGrid.onlyAt p v) p) 1 =
      vec v 0 + Complex.I * vec v 1 := two_ticks_false L p k v
  rw [e0, e1] at h
  have hr : ((weight (APFOne.Mirror.runThrough L [.tick k, .tick k] (APFPaper6.MarkGrid.onlyAt p v) p) : ℤ) : ℝ) =
      ((2 * weight v : ℤ) : ℝ) := by
    rw [← h]
    push_cast
    rw [← h']
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    ring
  exact_mod_cast hr

theorem two_ticks_returns (L : APFOne.Quarter.LinksQ) (p : V3) (k : Fin 3) : Returns L p [.tick k, .tick k] :=
  ⟨2, by norm_num, two_ticks_weight L p k⟩

theorem two_ticks_matrix (L : APFOne.Quarter.LinksQ) (p : V3) (k : Fin 3) :
    retMat L [.tick k, .tick k] p = !![Complex.I, 1; 1, Complex.I] := by
  have c1t : cpart true e1 = 1 := by apply Complex.ext <;> simp [cpart, e1]
  have c1f : cpart false e1 = 0 := by apply Complex.ext <;> simp [cpart, e1]
  have c2t : cpart true e2 = 0 := by apply Complex.ext <;> simp [cpart, e2]
  have c2f : cpart false e2 = 1 := by apply Complex.ext <;> simp [cpart, e2]
  ext i j
  fin_cases i <;> fin_cases j
  · show cpart true (APFOne.Mirror.runThrough L [.tick k, .tick k] (APFPaper6.MarkGrid.onlyAt p e1) p) = Complex.I
    rw [two_ticks_true, c1t, c1f]; ring
  · show cpart true (APFOne.Mirror.runThrough L [.tick k, .tick k] (APFPaper6.MarkGrid.onlyAt p e2) p) = 1
    rw [two_ticks_true, c2t, c2f]; ring
  · show cpart false (APFOne.Mirror.runThrough L [.tick k, .tick k] (APFPaper6.MarkGrid.onlyAt p e1) p) = 1
    rw [two_ticks_false, c1t, c1f]; ring
  · show cpart false (APFOne.Mirror.runThrough L [.tick k, .tick k] (APFPaper6.MarkGrid.onlyAt p e2) p) = Complex.I
    rw [two_ticks_false, c2t, c2f]; ring

theorem at_every_place_some_process_moves_a_state (L : APFOne.Quarter.LinksQ) (p : V3) :
    ∃ (l : Ret L p) (s : Mix), rhoOf (retAct L p l s) ≠ rhoOf s := by
  refine ⟨⟨[.tick 0, .tick 0], two_ticks_returns L p 0⟩,
    ⟨1, ⟨fun _ => (1, e1), ⟨fun _ => ⟨by norm_num, by simp [e1, weight]⟩, by simp⟩⟩⟩, ?_⟩
  intro h
  have h11 := congrFun (congrFun h 1) 1
  have hl : rhoOf (retAct L p ⟨[.tick 0, .tick 0], two_ticks_returns L p 0⟩
      ⟨1, ⟨fun _ => (1, e1), ⟨fun _ => ⟨by norm_num, by simp [e1, weight]⟩, by simp⟩⟩⟩) 1 1 =
      ((((1 : ℚ) : ℝ) / (weight (APFOne.Mirror.runThrough L [.tick 0, .tick 0]
        (APFPaper6.MarkGrid.onlyAt p e1) p) : ℝ) : ℝ) : ℂ) *
      ket (vec (APFOne.Mirror.runThrough L [.tick 0, .tick 0] (APFPaper6.MarkGrid.onlyAt p e1) p)) 1 1 := by
    show ∑ _k : Fin 1, ((((1 : ℚ) : ℝ) / (weight (APFOne.Mirror.runThrough L [.tick 0, .tick 0]
        (APFPaper6.MarkGrid.onlyAt p e1) p) : ℝ) : ℝ) : ℂ) *
      ket (vec (APFOne.Mirror.runThrough L [.tick 0, .tick 0] (APFPaper6.MarkGrid.onlyAt p e1) p)) 1 1 = _
    rw [Fin.sum_univ_one]
  have hr : rhoOf ⟨1, ⟨fun _ => (1, e1), ⟨fun _ => ⟨by norm_num, by simp [e1, weight]⟩, by simp⟩⟩⟩ 1 1 =
      ((((1 : ℚ) : ℝ) / (weight e1 : ℝ) : ℝ) : ℂ) * ket (vec e1) 1 1 := by
    simp only [rhoOf, Fin.sum_univ_one]
  rw [hl, hr, two_ticks_weight] at h11
  have v1 : vec (APFOne.Mirror.runThrough L [.tick 0, .tick 0] (APFPaper6.MarkGrid.onlyAt p e1) p) 1 = 1 := by
    show cpart false _ = 1
    rw [two_ticks_false]
    have c1t : cpart true e1 = 1 := by apply Complex.ext <;> simp [cpart, e1]
    have c1f : cpart false e1 = 0 := by apply Complex.ext <;> simp [cpart, e1]
    rw [c1t, c1f]; ring
  have w1 : vec e1 1 = 0 := by apply Complex.ext <;> simp [vec, cpart, e1]
  simp only [ket, v1, w1] at h11
  norm_num [e1, weight] at h11

theorem one_rank_and_item_vi_for_the_bridges_at_every_place (L : APFOne.Quarter.LinksQ) :
    ∃ R : ∀ p : V3, APFTarget.SoundRep (bridge L p),
      APFTarget.KRank R ∧ ∀ p, APFTarget.ProcessRep (R p) (procs L p) :=
  ⟨fun p => { n := 2
              ρ := rhoOf
              e := effOf L p
              effects_pos := effects_pos L p
              states_density := states_density
              meas_sum := fun m => meas_sum L p m
              weight_trace := fun s x => weight_trace L p s x },
   ⟨2, fun _ => rfl⟩, fun p l => every_process_acts_through_one_kraus_operator L p l⟩

theorem under_the_tube_form_items_i_to_iv_and_vi_hold_at_every_place_with_one_rank_and_a_process_moves_a_state :
    (∃ R : ∀ p : V3, APFTarget.SoundRep (bridge APFOne.TubeForm.tubeFormLinks p),
      APFTarget.KRank R ∧ ∀ p, APFTarget.ProcessRep (R p) (procs APFOne.TubeForm.tubeFormLinks p)) ∧
    ∀ p : V3, ∃ (l : Ret APFOne.TubeForm.tubeFormLinks p) (s : Mix),
      rhoOf (retAct APFOne.TubeForm.tubeFormLinks p l s) ≠ rhoOf s :=
  ⟨one_rank_and_item_vi_for_the_bridges_at_every_place _, at_every_place_some_process_moves_a_state _⟩

theorem rho_act_single (L : APFOne.Quarter.LinksQ) (p : V3) (l : Ret L p) (X : Num4) (hX : weight X ≠ 0)
    (a b : Fin 2) :
    rhoOf (retAct L p l ⟨1, ⟨fun _ => (1, X), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩) a b =
      ((((1 : ℚ) : ℝ) / (weight (APFOne.Mirror.runThrough L l.1 (APFPaper6.MarkGrid.onlyAt p X) p) : ℝ) : ℝ) : ℂ) *
        ket (vec (APFOne.Mirror.runThrough L l.1 (APFPaper6.MarkGrid.onlyAt p X) p)) a b := by
  show ∑ _k : Fin 1, ((((1 : ℚ) : ℝ) / (weight (APFOne.Mirror.runThrough L l.1
      (APFPaper6.MarkGrid.onlyAt p X) p) : ℝ) : ℝ) : ℂ) *
    ket (vec (APFOne.Mirror.runThrough L l.1 (APFPaper6.MarkGrid.onlyAt p X) p)) a b = _
  rw [Fin.sum_univ_one]

theorem dephasing_sums_to_one :
    (∑ i, APFTarget.ct ((![!![1, 0; 0, 0], !![0, 0; 0, 1]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i) *
      (![!![1, 0; 0, 0], !![0, 0; 0, 1]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i) = 1 := by
  ext a b
  rw [APFTarget.msum_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, APFTarget.ct]

theorem the_bridges_processes_do_not_meet_KProcess (L : APFOne.Quarter.LinksQ) (p : V3) :
    ∃ R : APFTarget.SoundRep (bridge L p), R.n = 2 ∧ APFTarget.ProcessRep R (procs L p) ∧
      ¬ APFTarget.KProcess R (procs L p) := by
  refine ⟨{ n := 2
            ρ := rhoOf
            e := effOf L p
            effects_pos := effects_pos L p
            states_density := states_density
            meas_sum := fun m => meas_sum L p m
            weight_trace := fun s x => weight_trace L p s x },
    rfl, fun l => every_process_acts_through_one_kraus_operator L p l, ?_⟩
  intro hK
  obtain ⟨l, hl⟩ := hK 2 ![!![1, 0; 0, 0], !![0, 0; 0, 1]] dephasing_sums_to_one
  have hX : weight (⟨1, 0, 1, 0⟩ : Num4) ≠ 0 := by simp [weight]
  have e : ∀ a b : Fin 2, rhoOf (retAct L p l ⟨1, ⟨fun _ => (1, ⟨1, 0, 1, 0⟩), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩) a b =
      (∑ i, (![!![1, 0; 0, 0], !![0, 0; 0, 1]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i *
        rhoOf ⟨1, ⟨fun _ => (1, ⟨1, 0, 1, 0⟩), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩ *
        APFTarget.ct ((![!![1, 0; 0, 0], !![0, 0; 0, 1]] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) i)) a b :=
    fun a b => congrFun (congrFun (hl ⟨1, ⟨fun _ => (1, ⟨1, 0, 1, 0⟩), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩) a) b
  have r00 : rhoOf ⟨1, ⟨fun _ => (1, ⟨1, 0, 1, 0⟩), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩ 0 0 = 1 / 2 := by
    simp [rhoOf, ket, vec, cpart, weight, Complex.ext_iff]
  have r11 : rhoOf ⟨1, ⟨fun _ => (1, ⟨1, 0, 1, 0⟩), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩ 1 1 = 1 / 2 := by
    simp [rhoOf, ket, vec, cpart, weight, Complex.ext_iff]
  have h00 := e 0 0
  have h01 := e 0 1
  have h11 := e 1 1
  rw [rho_act_single L p l _ hX] at h00 h01 h11
  generalize rhoOf ⟨1, ⟨fun _ => (1, ⟨1, 0, 1, 0⟩), ⟨fun _ => ⟨by norm_num, hX⟩, by simp⟩⟩⟩ = ρ at h00 h01 h11 r00 r11
  generalize ((((1 : ℚ) : ℝ) / (weight (APFOne.Mirror.runThrough L l.1
    (APFPaper6.MarkGrid.onlyAt p ⟨1, 0, 1, 0⟩) p) : ℝ) : ℝ) : ℂ) = A at h00 h01 h11
  generalize vec (APFOne.Mirror.runThrough L l.1 (APFPaper6.MarkGrid.onlyAt p ⟨1, 0, 1, 0⟩) p) = u at h00 h01 h11
  simp [APFTarget.msum_apply, Fin.sum_univ_two, Matrix.mul_apply, APFTarget.ct, ket] at h00 h01 h11
  rw [r00] at h00
  rw [r11] at h11
  rcases h01 with h | h | h
  · rw [h] at h00; norm_num at h00
  · rw [h] at h00; norm_num at h00
  · rw [h] at h11; norm_num at h11

end APFBridge
