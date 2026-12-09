/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 332, 2026-12-01; not gated, not reviewed)
name: APFOne_from_the_register_at_either_corner_and_any_start_of_helper_3_the_diagonal_pairs_instrument_holds_for_the_one_world_so_a_second_instrument_needs_only_the_register_read
title: From the register at either corner and any start of helper 3, the diagonal pair's instrument holds for the one
 world; so a second instrument needs only the register read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 12:31 Pacific: "proceed". This seat's MSG_353 (12:43), section 3,
 and its reading of 12:40, points 2 to 4; Sib's NOTE of 12:11, section 4, and MSG_352, section 3 (before a second
 instrument: the register read, brought back to carrier 0's parity, and turned to a half on each side). Rows 247
 (dual_near, sandwich_bound, cs_bound, readOutS_sum, kronF_onWay2, kron_add_right, kronS_add_left,
 sum_norm_kron_single, kronS_entry_bound), 248 (the_register_reading, kron_single_read, diag_ct), 249
 (graft_sumX, sumX_of_commuting, onWay2_comm_kronF, lift_labelled_leaves), 250 (held3_reg), 236 (steer, regTurn,
 ryM, prepReg, readReg, read_steer, steer_in_closure, steerGates_unitary, ryM_unitary), 233 and 232
 (the_three_held_and_one_helper, sum_split, wt_cast, wt_nonneg). Sib's row 255 (hcz under row 250's Inv), her
 kron_read, leaves_sum_oneM and jsem4_complete.
status: PROVED, for all instruments in items 1 to 3; for the one world's sem and rule of meeting in items 4 and 5,
 with no hypothesis on CZ.
statement: in words. P_r puts the carriers' corner beside the register at its corner r; w is helper 3's start.
 1. (resInS_iso, Pb_iso, sum_norm_Pb) Helper 3 at w beside the three held has weight |w|²; P_r is an isometry, and
    each of its columns has entries of total size one.
 2. (the_instrument_from_a_corner) Row 247 from the register at corner r and helper 3 at any w: the sum over t's
    leaves of Kᴴ ((F beside 1) times G o) K, between that start, is at most (ε + 16η) |w|² Σ|F| from |w|² P_rᴴ Qᴴ
    (F beside the projector) Q P_r.
 3. (carriers_sum_at) Row 249's carriers_sum from any start.
 4. (regTurn_Pb, the_target_at_a_corner) The register at corner r, turned by nought or a quarter turn, is ± the
    register at its first corner; so with Q the steered turn after that turn, P_rᴴ Qᴴ (F beside the projector) Q P_r
    is D_o F D_o.
 5. (the last theorem) For every sem whose four instruments are the one world's, with the one world's rule of
    meeting: for every θ, every corner r, every ε above nought and every s where row 250's Inv holds, there are a
    tree t from s ending where Inv holds and readings of the register leaving the other numbers where they were,
    such that for every F on the carriers and every start w of helper 3, the graft's carriers' maps C on answer o,
    from the register at corner r and helper 3 at w, have Σ Cᴴ F C at most ε |w|² Σ|F| from |w|² D_o F D_o.
note: Sib's plan of 12:11 turns the register to a half on each side by a tree near that turn before a second
 instrument. This row takes the register at a corner instead, which a reading leaves exactly; the turn to a half is
 folded into the tree near Q. So before a second instrument only the register's reading is needed, and helper 3 is
 not reset. Not said: that reading, or where it leaves the register's place (a reading of Sib's xread_flips); the
 measurement clause (item 7); the assembly (item 8). No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_for_the_one_worlds_sem_and_rule_of_meeting_where_the_register_and_carrier_1_sit_at_carrier_0s_parity_the_CZs_are_approached_and_the_diagonal_pairs_instrument_asks_nothing_of_CZ

set_option autoImplicit false

open Matrix APFOne.Split APFOne.Steer APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.Fragment
  APFSib.LabelTree APFOne.Chain APFSib.JointFrag APFSib.ResRetry

namespace APFOne.InstrCornerThm
open APFSib.ResWorldThm APFOne.SplitThm APFSib.LabelTreeThm APFOne.InstrThm APFOne.SteerThm
  APFOne.InstrOneWorldThm APFOne.InstrLeavesThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

section Generic

theorem resInS_iso (w : Fin 2 → ℂ) :
    (resInS split3 w)ᴴ * resInS split3 w = ((wtF w : ℝ) : ℂ) • (1 : Matrix W8 W8 ℂ) := by
  ext x x'
  rw [wt_cast]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, resInS, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [sum_split split3 _ (fun x'' y => star (if x'' = x then w y else 0) * (if x'' = x' then w y else 0))
    (fun r => rfl)]
  by_cases h : x = x'
  · subst h
    simp only [if_true, mul_one]
    rw [Finset.sum_eq_single x]
    · simp only [if_true]
      exact Finset.sum_congr rfl fun y _ => by ring
    · intro b _ hb; simp [hb]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · simp only [h, if_false, mul_zero]
    refine Finset.sum_eq_zero fun x'' _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : x'' = x
    · have : ¬ x'' = x' := fun h2 => h (h1.symm.trans h2)
      simp [this]
    · simp [h1]

theorem Pb_iso (b : Fin 2) :
    (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = b then (1 : ℂ) else 0)ᴴ *
      (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = b then (1 : ℂ) else 0) = 1 := by
  ext c c'
  rcases c with ⟨c1, c2⟩
  rcases c' with ⟨d1, d2⟩
  fin_cases b <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases d1 <;> fin_cases d2 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem sum_norm_Pb (b : Fin 2) (c : Fin 2 × Fin 2) :
    ∑ x : W8, ‖(Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = b then (1 : ℂ) else 0) x c‖ = 1 := by
  rcases c with ⟨c1, c2⟩
  fin_cases b <;> fin_cases c1 <;> fin_cases c2 <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two]

end Generic

section Instrument

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J}

theorem the_instrument_from_a_corner (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s0 : J}
    (t : TreeM Bt isem s0) (Q : Matrix W8 W8 ℂ) (ε : ℝ)
    (ht : ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ) (i i' : W8),
      ‖(chanS split3 t w ρ - ((wtF w : ℝ) : ℂ) • (Q * ρ * Qᴴ) : Matrix W8 W8 ℂ) i i'‖ ≤
        ε * wtF w * ∑ a, ∑ b, ‖ρ a b‖)
    (G : J → Fin 2 → M2') (η : ℝ) (hη : 0 ≤ η) (o : Fin 2)
    (hG : ∀ s' a b, ‖(G s' o - Matrix.single o o (1 : ℂ)) a b‖ ≤ η) (F : M4) (r : Fin 2) (w : Fin 2 → ℂ)
    (c c' : Fin 2 × Fin 2) :
    ‖((resInS split3 w *
          Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0)ᴴ *
        (∑ l, (leafKM t l)ᴴ * (APFTarget.kron F 1 * onWay4 2 (G (leafEndM t l) o)) * leafKM t l) *
        (resInS split3 w *
          Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0) -
      ((wtF w : ℝ) : ℂ) •
        ((Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0)ᴴ *
          (Qᴴ * APFTarget.kron F (Matrix.single o o (1 : ℂ)) * Q) *
          (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0)) : M4) c c'‖ ≤
      (ε + 16 * η) * wtF w * ∑ a, ∑ b, ‖F a b‖ := by
  set Pm : Matrix W8 (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0 with hPm
  set Zo : M2' := Matrix.single o o (1 : ℂ) with hZo
  set B : Matrix W8 W8 ℂ := APFTarget.kron F Zo with hB
  set R : Matrix W4 W8 ℂ := resInS split3 w with hR
  set nF : ℝ := ∑ a, ∑ b, ‖F a b‖ with hnF
  have hnF0 : 0 ≤ nF := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hw0 : 0 ≤ wtF w := wt_nonneg w
  have hsplit : ∀ l, APFTarget.kron F 1 * onWay4 2 (G (leafEndM t l) o) =
      kronS split3 B 1 + kronS split3 (APFTarget.kron F (G (leafEndM t l) o - Zo)) 1 := by
    intro l
    rw [kronF_onWay2, hB, ← kronS_add_left, ← kron_add_right, add_sub_cancel]
  simp_rw [hsplit, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  rw [Matrix.mul_add, Matrix.add_mul, add_sub_right_comm, Matrix.add_apply]
  set A : Fin (leafNM t) × Fin 2 → Matrix W8 W8 ℂ := fun q => readOutS split3 q.2 * leafKM t q.1 * R with hA
  have e1 : (R * Pm)ᴴ * (∑ l, (leafKM t l)ᴴ * kronS split3 B 1 * leafKM t l) * (R * Pm) =
      Pmᴴ * (∑ q, (A q)ᴴ * B * A q) * Pm := by
    rw [← readOutS_sum, Fintype.sum_prod_type, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_sum, Matrix.sum_mul, hA, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have e2 : (R * Pm)ᴴ * (∑ l, (leafKM t l)ᴴ * kronS split3 B 1 * leafKM t l) * (R * Pm) -
      ((wtF w : ℝ) : ℂ) • (Pmᴴ * (Qᴴ * B * Q) * Pm) =
      Pmᴴ * (∑ q, (A q)ᴴ * B * A q - ((wtF w : ℝ) : ℂ) • (Qᴴ * B * Q)) * Pm := by
    rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hdual : ∀ (ρ : Matrix W8 W8 ℂ) (i i' : W8),
      ‖(∑ q, A q * ρ * (A q)ᴴ - ((wtF w : ℝ) : ℂ) • (Q * ρ * Qᴴ) : Matrix W8 W8 ℂ) i i'‖ ≤
        (ε * wtF w) * ∑ a, ∑ b, ‖ρ a b‖ := fun ρ i i' => ht w ρ i i'
  have hmain : ‖((R * Pm)ᴴ * (∑ l, (leafKM t l)ᴴ * kronS split3 B 1 * leafKM t l) * (R * Pm) -
      ((wtF w : ℝ) : ℂ) • (Pmᴴ * (Qᴴ * B * Q) * Pm)) c c'‖ ≤ ε * wtF w * nF := by
    rw [e2]
    have hb := sandwich_bound Pm _ ((ε * wtF w) * ∑ i, ∑ j, ‖B i j‖)
      (fun x x' => dual_near A Q (wtF w) (ε * wtF w) hdual B x x') c c'
    rw [sum_norm_Pb, sum_norm_Pb, hB, sum_norm_kron_single] at hb
    linarith
  have hrest : ‖((R * Pm)ᴴ * (∑ l, (leafKM t l)ᴴ *
      kronS split3 (APFTarget.kron F (G (leafEndM t l) o - Zo)) 1 * leafKM t l) * (R * Pm)) c c'‖ ≤
      16 * η * wtF w * nF := by
    have hb := cs_bound (fun l => leafKM t l) (leaves_sum_oneM hc t)
      (fun l => kronS split3 (APFTarget.kron F (G (leafEndM t l) o - Zo)) 1) (nF * η)
      (mul_nonneg hnF0 hη)
      (fun l p p' => kronS_entry_bound F _ η (fun a b => hG _ a b) p p') (R * Pm) c c'
    have hiso : (R * Pm)ᴴ * (R * Pm) = ((wtF w : ℝ) : ℂ) • (1 : M4) := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ, hR, resInS_iso,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hPm, Pb_iso]
    rw [hiso] at hb
    have hcard : (Fintype.card W4 : ℝ) = 16 := by norm_num [W4]
    rw [hcard] at hb
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re] at hb
    nlinarith
  calc _ ≤ ‖((R * Pm)ᴴ * (∑ l, (leafKM t l)ᴴ * kronS split3 B 1 * leafKM t l) * (R * Pm) -
      ((wtF w : ℝ) : ℂ) • (Pmᴴ * (Qᴴ * B * Q) * Pm)) c c'‖ + ‖((R * Pm)ᴴ * (∑ l, (leafKM t l)ᴴ *
      kronS split3 (APFTarget.kron F (G (leafEndM t l) o - Zo)) 1 * leafKM t l) * (R * Pm)) c c'‖ :=
        norm_add_le _ _
    _ ≤ ε * wtF w * nF + 16 * η * wtF w * nF := add_le_add hmain hrest
    _ = (ε + 16 * η) * wtF w * nF := by ring

end Instrument

section FourNumbers

variable {J : Type} {B : J → Type} {isem : ∀ s, B s → InstM W4 J} {k : ℕ}

theorem carriers_sum_at {s : J} (T : LTreeM B isem k s) (o : Fin k) (F : M4) (In : Matrix W4 (Fin 2 × Fin 2) ℂ) :
    (∑ q : Fin (leafNM (bare T)) × (Fin 2 × Fin 2), if labelOf T q.1 = o then
        (readOut q.2 * leafKM (bare T) q.1 * In)ᴴ * F * (readOut q.2 * leafKM (bare T) q.1 * In)
      else 0) =
      Inᴴ * (∑ l, if labelOf T l = o then
        (leafKM (bare T) l)ᴴ * APFTarget.kron F (1 : M4) * leafKM (bare T) l else 0) * In := by
  rw [Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases h : labelOf T l = o
  · have e : ∀ hh : Fin 2 × Fin 2,
        (readOut hh * leafKM (bare T) l * In)ᴴ * F * (readOut hh * leafKM (bare T) l * In) =
        Inᴴ * (leafKM (bare T) l)ᴴ * ((readOut hh)ᴴ * F * readOut hh) * (leafKM (bare T) l * In) :=
      fun hh => by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [h, if_true]
    rw [Finset.sum_congr rfl (fun hh _ => e hh), ← Matrix.sum_mul, ← Matrix.mul_sum, kron_read]
    simp only [Matrix.mul_assoc]
  · simp only [h, if_false, Finset.sum_const_zero, Matrix.mul_zero, Matrix.zero_mul]

end FourNumbers

section TheOneWorld

open APFOne.Parity APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

theorem regTurn_Pb (r : Fin 2) :
    regTurn (if r = 0 then 0 else Real.pi / 2) *
      (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0) =
      (if r = 0 then (1 : ℂ) else -1) • prepReg := by
  ext ⟨⟨a1, a2⟩, q⟩ ⟨c1, c2⟩
  fin_cases r <;> fin_cases q <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases c1 <;> fin_cases c2 <;>
    simp [regTurn, APFTarget.kron, ryM, Matrix.mul_apply, prepReg, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply]

theorem the_target_at_a_corner (θ : Fin 2 × Fin 2 → ℝ) (F : M4) (o r : Fin 2) :
    (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0)ᴴ *
        ((steer θ * regTurn (if r = 0 then 0 else Real.pi / 2))ᴴ * APFTarget.kron F (Matrix.single o o (1 : ℂ)) *
          (steer θ * regTurn (if r = 0 then 0 else Real.pi / 2))) *
        (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0) =
      (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) * F *
        (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) := by
  set Pr : Matrix W8 (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0 with hPr
  have e1 : Prᴴ * ((steer θ * regTurn (if r = 0 then 0 else Real.pi / 2))ᴴ *
      APFTarget.kron F (Matrix.single o o (1 : ℂ)) * (steer θ * regTurn (if r = 0 then 0 else Real.pi / 2))) * Pr =
      (steer θ * (regTurn (if r = 0 then 0 else Real.pi / 2) * Pr))ᴴ * APFTarget.kron F (Matrix.single o o (1 : ℂ)) *
        (steer θ * (regTurn (if r = 0 then 0 else Real.pi / 2) * Pr)) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have e2 : (steer θ * prepReg)ᴴ * ((readReg o)ᴴ * F * readReg o) * (steer θ * prepReg) =
      (readReg o * steer θ * prepReg)ᴴ * F * (readReg o * steer θ * prepReg) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hD := read_steer θ o
  have hDc : (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ))ᴴ =
      Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ) := by
    by_cases h : o = 0
    · simp only [h, if_true]; exact diag_ct _
    · simp only [h, if_false]; exact diag_ct _
  have hsg : star (if r = 0 then (1 : ℂ) else -1) * (if r = 0 then (1 : ℂ) else -1) = 1 := by
    split_ifs <;> simp
  rw [e1, regTurn_Pb, Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, kron_single_read, e2, hD, hDc, hsg, one_smul]

theorem for_the_one_world_from_the_register_at_either_corner_and_any_start_of_helper_3_the_diagonal_pairs_instrument
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s)
    (θ : Fin 2 × Fin 2 → ℝ) (r : Fin 2) (ε : ℝ) (hε : 0 < ε) (s : Fin 4 → Sit)
    (hs : par (s 1).2.2 = par (s 0).2.2 ∧ par (s 2).2.2 = par (s 0).2.2) :
    ∃ (t : TreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) s)
      (f : ∀ s' : Fin 4 → Sit, LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) 2 s'),
      ProductLeavesS split3 t ∧
      EndsIn (fun e : Fin 4 → Sit => par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2) t ∧
      (∀ s' l i', i' ≠ 2 → leafEndM (bare (f s')) l i' = s' i') ∧
      ∀ (F : M4) (o : Fin 2) (w : Fin 2 → ℂ) (c c' : Fin 2 × Fin 2),
        ‖((∑ q : Fin (leafNM (bare (graftL t f))) × (Fin 2 × Fin 2), if labelOf (graftL t f) q.1 = o then
            (readOut q.2 * leafKM (bare (graftL t f)) q.1 * (resInS split3 w *
              Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0))ᴴ * F *
            (readOut q.2 * leafKM (bare (graftL t f)) q.1 * (resInS split3 w *
              Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0))
            else 0) -
          ((wtF w : ℝ) : ℂ) •
            ((Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ) else ((Real.sin (θ p) : ℝ) : ℂ)) *
              F * (Matrix.diagonal fun p => if o = 0 then ((Real.cos (θ p) : ℝ) : ℂ)
                else ((Real.sin (θ p) : ℝ) : ℂ))) : M4) c c'‖ ≤
          ε * wtF w * ∑ a, ∑ b, ‖F a b‖ := by
  have hc := fun s b => APFSib.ResWorldThm.jsem4_complete sem oneWorldMeets s b
  have hcz := APFSib.NearCZHeldThm.for_the_one_world_under_the_builders_Inv_CZ_of_the_register_with_each_carrier_is_approached
    sem h0 h1 h2
  have hQ : steer θ * regTurn (if r = 0 then 0 else Real.pi / 2) ∈ Submonoid.closure steerGates :=
    Submonoid.mul_mem _ (steer_in_closure θ) (Submonoid.subset_closure (Or.inr (Or.inr ⟨_, rfl⟩)))
  obtain ⟨t, hprod, hends, ht⟩ := APFOne.SplitThm.the_three_held_and_one_helper hc
    (fun e : Fin 4 → Sit => par (e 1).2.2 = par (e 0).2.2 ∧ par (e 2).2.2 = par (e 0).2.2) steerGates
    (fun g hg => ⟨steerGates_unitary g hg, fun δ hδ s hs => by
      rcases hg with rfl | rfl | ⟨φ, rfl⟩
      · exact hcz 0 δ hδ s hs
      · exact hcz 1 δ hδ s hs
      · exact APFOne.RegisterThm.for_the_one_world_every_turn_of_the_register_is_approached sem h0 h2
          oneWorldMeets _ (fun s y hy hs => APFOne.HeldParityThm.held3_reg s y hy hs) (ryM φ) (ryM_unitary φ)
          δ hδ s hs⟩)
    (steer θ * regTurn (if r = 0 then 0 else Real.pi / 2)) hQ (ε / 2) (by positivity) s hs
  have hf : ∀ s' : Fin 4 → Sit, ∃ T : LTreeM (JAct4 (fun _ => Fin 4) oneWorldMeets) (jsem4 sem oneWorldMeets) 2 s',
      ∃ Gs : Fin 2 → M2', (∀ o, fullEff T o = onWay4 2 (Gs o)) ∧
        (∀ o a b, ‖(Gs o - Matrix.single o o (1 : ℂ)) a b‖ ≤ ε / 32) ∧
        (∀ l, ∃ M : M2', leafKM (bare T) l = onWay4 2 M) ∧
        (∀ l i', i' ≠ 2 → leafEndM (bare T) l i' = s' i') := by
    intro s'
    obtain ⟨L, hL⟩ := the_register_reading sem h0 h1 h2 h3 (s' 2) (ε / 32) (by positivity)
    obtain ⟨T, hT, hTl, hTe⟩ := lift_labelled_leaves sem oneWorldMeets 2 L s' rfl
    exact ⟨T, fun o => eff (APFSib.Measure.yesAt o L), hT, hL, hTl, hTe⟩
  choose f G hfG hGn hfl hfe using hf
  refine ⟨t, f, hprod, hends, hfe, fun F o w c c' => ?_⟩
  set In : Matrix W4 (Fin 2 × Fin 2) ℂ := resInS split3 w *
    Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c ∧ x.2 = r then (1 : ℂ) else 0 with hIn
  have hsum : (∑ q : Fin (leafNM (bare (graftL t f))) × (Fin 2 × Fin 2), if labelOf (graftL t f) q.1 = o then
      (readOut q.2 * leafKM (bare (graftL t f)) q.1 * In)ᴴ * F *
        (readOut q.2 * leafKM (bare (graftL t f)) q.1 * In) else 0) =
      Inᴴ * (∑ l, (leafKM t l)ᴴ * (APFTarget.kron F 1 * onWay4 2 (G (leafEndM t l) o)) * leafKM t l) * In := by
    rw [carriers_sum_at, graft_sumX]
    congr 2
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [sumX_of_commuting, hfG]
    intro l'
    obtain ⟨M, hM⟩ := hfl (leafEndM t l) l'
    rw [hM, onWay4_ct, onWay2_comm_kronF]
  rw [hsum]
  have h := the_instrument_from_a_corner hc t _ (ε / 2) ht G (ε / 32) (by positivity) o
    (fun s' a b => hGn s' o a b) F r w c c'
  rw [the_target_at_a_corner θ F o r] at h
  have hnF : 0 ≤ ∑ a, ∑ b, ‖F a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hw0 : 0 ≤ wtF w := wt_nonneg w
  refine h.trans (le_of_eq ?_)
  ring

end TheOneWorld

end APFOne.InstrCornerThm
