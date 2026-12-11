/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 314, 2026-11-30; not gated, not reviewed)
name: APFOne_each_branch_of_the_x_reading_is_a_multiple_of_a_row_on_a_unit_axis_so_for_the_one_world_only_prep_is_left_for_KProcessUnitary_on_the_joint
title: Each branch of the x-reading is a multiple of a row on a unit axis, so for the one world only prep is left for
 KProcessUnitary on the joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 13:39 Pacific: "proceed". Sib's MSG_301 (13:28): hrd from
 xread_reading_shape is hers unless the builder takes it; this seat's MSG_302 (13:50) takes it. The x-reading's
 branch maps (xreadRaw_K, xread_K0 to xread_K7), worldXread_eq and readCoin_fit (Sib's one-world files), pass 304's
 norm_of_normSq_one, Sib's rowAxis (row 184) and her row 196
 (for_the_one_world_given_prep_and_readings_the_joint_fragment_meets_KProcessUnitary_on_rank_four).
status: PROVED, from the files named; the last theorem is conditional on prep alone.
statement: in words.
 1. (rowA_top, rowA_bot) Where a has size one, the row (a, ±b) is a√2 times rowAxis (±) (conj a · b).
 2. (axis_side, rowB_top, rowB_bot) Where a and b have size one and conj a · b is real or imaginary, the row (b, ±a)
    is b√2 times rowAxis on the same axis, its side the sign, flipped where the axis is imaginary.
 3. (xread_rows) So each of the x-reading's eight branch maps, at every coin whose parts have size one with
    conj a · b real or imaginary, is a multiple of a corner |e⟩ beside a row rowAxis (side) (conj a · b): the first
    corner on branches 0, 1, 4 and 5, the second on the rest, the side read off the branch and the axis's kind.
 4. (the_x_reading_leaves_a_corner_read_on_a_unit_axis) For every sem whose instrument 1 is the one world's
    x-reading, there are sides and an axis at every situation with every branch of the reading act κ · |e⟩⟨rowAxis|,
    e a corner, the axis of size one: Sib's hrd (with y the corner) and hax.
 5. (for_the_one_world_given_prep_the_joint_fragment_meets_KProcessUnitary_on_rank_four) For row 173's sem and every
    rule of meeting: given prep's reset form, a chance q in (0, 1] with hq, and prep ending where the carriers share
    a parity, the joint fragment at every s0 whose carriers share a parity has a sound representation of rank four
    with ProcessRep, the state clause and KProcessUnitary.
note: The reading act is the x-reading at the helper's own situation, rd x = 1. Only prep is left, with the open
 point Sib names: the flat resource itself. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_with_corrections_near_their_mark_the_retries_are_the_chainings_CZ_gate_and_for_the_one_world_given_prep_and_readings_the_joint_fragment_meets_KProcessUnitary_on_rank_four

set_option autoImplicit false

open Matrix APFSib.CZResource

namespace APFOne.ReadAxisThm

theorem sqrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  rw [Ne, Complex.ofReal_eq_zero]
  positivity

theorem rowA_top (a b : ℂ) (ha : a * star a = 1) (m : Bool) :
    !![a, (if m then b else -b); 0, 0] =
      (a * ((Real.sqrt 2 : ℝ) : ℂ)) • vecMulVec ![1, 0] (rowAxis m (star a * b)) := by
  have h2 := sqrt2_ne
  have ha' : a * (starRingEnd ℂ) a = 1 := by rw [← Complex.star_def]; exact ha
  ext i k
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases k <;> cases m <;>
    simp [rowAxis] <;> field_simp <;>
    first | linear_combination (-b) * ha' | linear_combination (2 * b) * ha' | linear_combination b * ha'

theorem rowA_bot (a b : ℂ) (ha : a * star a = 1) (m : Bool) :
    !![0, 0; a, (if m then b else -b)] =
      (a * ((Real.sqrt 2 : ℝ) : ℂ)) • vecMulVec ![0, 1] (rowAxis m (star a * b)) := by
  have h2 := sqrt2_ne
  have ha' : a * (starRingEnd ℂ) a = 1 := by rw [← Complex.star_def]; exact ha
  ext i k
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases k <;> cases m <;>
    simp [rowAxis] <;> field_simp <;>
    first | linear_combination (-b) * ha' | linear_combination (2 * b) * ha' | linear_combination b * ha'

theorem axis_side (a b : ℂ) (ha : a * star a = 1) (hb : b * star b = 1)
    (hv : star (star a * b) = star a * b ∨ star (star a * b) = -(star a * b)) (m : Bool) :
    b * (if (m == decide (star (star a * b) = star a * b)) then star a * b else -(star a * b)) =
      (if m then a else -a) := by
  have hsv : star (star a * b) = a * star b := by rw [star_mul', star_star, mul_comm]
  have hn : (star a * b) * star (star a * b) = 1 := by
    rw [hsv]; linear_combination (b * star b) * ha + hb
  rcases hv with hre | him
  · rw [decide_eq_true hre]
    have hbv : b * (star a * b) = a := by
      rw [← hre, hsv]; linear_combination a * hb
    cases m
    · simp only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, if_false]
      rw [mul_neg, hbv]
    · simp only [Bool.true_beq, if_true]
      exact hbv
  · have hne : ¬ star (star a * b) = star a * b := by
      intro h
      have h0 : star a * b = 0 := by
        have := h.symm.trans him
        linear_combination (1 / 2 : ℂ) * this
      rw [h0, zero_mul] at hn
      exact zero_ne_one hn
    rw [decide_eq_false hne]
    have hbv : b * (star a * b) = -a := by
      have : star a * b = -(a * star b) := by rw [← hsv, him, neg_neg]
      rw [this]; linear_combination (-a) * hb
    cases m
    · simp only [Bool.false_beq, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      exact hbv
    · simp only [Bool.true_beq, Bool.false_eq_true, if_false, if_true]
      rw [mul_neg, hbv, neg_neg]

theorem rowB_top (a b : ℂ) (ha : a * star a = 1) (hb : b * star b = 1)
    (hv : star (star a * b) = star a * b ∨ star (star a * b) = -(star a * b)) (m : Bool) :
    !![b, (if m then a else -a); 0, 0] = (b * ((Real.sqrt 2 : ℝ) : ℂ)) •
      vecMulVec ![1, 0] (rowAxis (m == decide (star (star a * b) = star a * b)) (star a * b)) := by
  have h2 := sqrt2_ne
  have hs := axis_side a b ha hb hv m
  generalize (m == decide (star (star a * b) = star a * b)) = σ at hs ⊢
  generalize star a * b = v at hs ⊢
  ext i k
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases k <;> cases σ <;> cases m <;> simp [rowAxis] at hs ⊢ <;> field_simp <;>
    first | linear_combination hs | linear_combination (-1) * hs

theorem rowB_bot (a b : ℂ) (ha : a * star a = 1) (hb : b * star b = 1)
    (hv : star (star a * b) = star a * b ∨ star (star a * b) = -(star a * b)) (m : Bool) :
    !![0, 0; b, (if m then a else -a)] = (b * ((Real.sqrt 2 : ℝ) : ℂ)) •
      vecMulVec ![0, 1] (rowAxis (m == decide (star (star a * b) = star a * b)) (star a * b)) := by
  have h2 := sqrt2_ne
  have hs := axis_side a b ha hb hv m
  generalize (m == decide (star (star a * b) = star a * b)) = σ at hs ⊢
  generalize star a * b = v at hs ⊢
  ext i k
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases k <;> cases σ <;> cases m <;> simp [rowAxis] at hs ⊢ <;> field_simp <;>
    first | linear_combination hs | linear_combination (-1) * hs

section XRead

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFSib.WorldInst APFBridge

theorem xread_rows {S : Type} (k1 k2 : Fin 3) (l1 l2 : V3 → ZMod 4) (p : V3)
    (w : Num4) (r : ℂ) (nxt : V3 → S)
    (ha : cpart true w * star (cpart true w) = 1) (hb : cpart false w * star (cpart false w) = 1)
    (hv : star (star (cpart true w) * cpart false w) = star (cpart true w) * cpart false w ∨
      star (star (cpart true w) * cpart false w) = -(star (cpart true w) * cpart false w))
    (j : Fin 8) :
    ∃ κ : ℂ, (xreadRaw k1 l1 k2 l2 p w r nxt).K j = κ • vecMulVec
      (if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then ![1, 0] else ![0, 1])
      (rowAxis (if j.val = 1 ∨ j.val = 2 then true
        else if j.val = 4 ∨ j.val = 7 then
          (true == decide (star (star (cpart true w) * cpart false w) = star (cpart true w) * cpart false w))
        else if j.val = 5 ∨ j.val = 6 then
          (false == decide (star (star (cpart true w) * cpart false w) = star (cpart true w) * cpart false w))
        else false) (star (cpart true w) * cpart false w)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := xreadRaw_K k1 k2 l1 l2 p w r nxt
  have A0 := rowA_top (cpart true w) (cpart false w) ha false
  have A1 := rowA_top (cpart true w) (cpart false w) ha true
  have A2 := rowA_bot (cpart true w) (cpart false w) ha true
  have A3 := rowA_bot (cpart true w) (cpart false w) ha false
  have B4 := rowB_top (cpart true w) (cpart false w) ha hb hv true
  have B5 := rowB_top (cpart true w) (cpart false w) ha hb hv false
  have B6 := rowB_bot (cpart true w) (cpart false w) ha hb hv false
  have B7 := rowB_bot (cpart true w) (cpart false w) ha hb hv true
  simp only [Bool.false_eq_true, if_false, if_true] at A0 A1 A2 A3 B4 B5 B6 B7
  obtain ⟨jv, hjv⟩ := j
  interval_cases jv
  · rw [show (⟨0, hjv⟩ : Fin 8) = 0 from rfl]
    rw [if_pos (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    have h := e0
    rw [xread_K0, A0, smul_smul, smul_smul] at h
    exact ⟨_, h⟩
  · rw [show (⟨1, hjv⟩ : Fin 8) = 1 from rfl]
    rw [if_pos (by decide), if_pos (by decide)]
    have h := e1
    rw [xread_K1, A1, smul_smul, smul_smul] at h
    exact ⟨_, h⟩
  · rw [show (⟨2, hjv⟩ : Fin 8) = 2 from rfl]
    rw [if_neg (by decide), if_pos (by decide)]
    have h := e2
    rw [xread_K2, A2, smul_smul, smul_smul] at h
    exact ⟨_, h⟩
  · rw [show (⟨3, hjv⟩ : Fin 8) = 3 from rfl]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    have h := e3
    rw [xread_K3, A3, smul_smul, smul_smul] at h
    exact ⟨_, h⟩
  · rw [show (⟨4, hjv⟩ : Fin 8) = 4 from rfl]
    rw [if_pos (by decide), if_neg (by decide), if_pos (by decide)]
    have h := e4
    rw [xread_K4, B4, smul_smul, smul_smul] at h
    exact ⟨_, h⟩
  · rw [show (⟨5, hjv⟩ : Fin 8) = 5 from rfl]
    rw [if_pos (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    have h := e5
    rw [xread_K5, B5, smul_smul, smul_smul] at h
    exact ⟨_, h⟩
  · rw [show (⟨6, hjv⟩ : Fin 8) = 6 from rfl]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    have h := e6
    rw [xread_K6, B6, smul_smul, smul_smul] at h
    exact ⟨_, h⟩
  · rw [show (⟨7, hjv⟩ : Fin 8) = 7 from rfl]
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    have h := e7
    rw [xread_K7, B7, smul_smul, smul_smul] at h
    exact ⟨_, h⟩

end XRead

section TheOneWorld

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFSib.WorldInst APFSib.WorldJoin APFBridge

theorem unit_of_normSq (c : ℂ) (h : Complex.normSq c = 1) : c * star c = 1 := by
  rw [Complex.star_def, Complex.mul_conj, h, Complex.ofReal_one]

theorem the_x_reading_leaves_a_corner_read_on_a_unit_axis (sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) :
    ∃ (rdSide : ∀ x : Sit, Fin (sem x 1).n → Bool) (axis : Sit → ℂ),
      (∀ (x : Sit) (j : Fin (sem x 1).n), ∃ κ : ℂ, (sem x 1).K j = κ •
        vecMulVec (if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then ![1, 0] else ![0, 1])
          (rowAxis (rdSide x j) (axis x))) ∧ (∀ x, ‖axis x‖ = 1) := by
  refine ⟨fun x j => if j.val = 1 ∨ j.val = 2 then true
      else if j.val = 4 ∨ j.val = 7 then
        (true == decide (star (star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2)) =
          star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2)))
      else if j.val = 5 ∨ j.val = 6 then
        (false == decide (star (star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2)) =
          star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2)))
      else false,
    fun x => star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2), fun x j => ?_,
    fun x => ?_⟩
  · obtain ⟨hA, hB, hv⟩ := readCoin_fit x.2.1 x.2.2
    have key : ∀ R : RawInst Sit, R = xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
        (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8)
        (fun q => (x.1, x.2.1 + 1, q)) → ∀ j : Fin R.n, ∃ κ : ℂ, R.K j = κ •
          vecMulVec (if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then ![1, 0] else ![0, 1])
          (rowAxis (if j.val = 1 ∨ j.val = 2 then true
            else if j.val = 4 ∨ j.val = 7 then
              (true == decide (star (star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2)) =
                star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2)))
            else if j.val = 5 ∨ j.val = 6 then
              (false == decide (star (star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2)) =
                star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2)))
            else false) (star (cpart true (readCoin x.2.1 x.2.2)) * cpart false (readCoin x.2.1 x.2.2))) := by
      intro R hR
      subst hR
      intro j
      exact xread_rows _ _ _ _ _ _ _ _ (unit_of_normSq _ hA) (unit_of_normSq _ hB) hv j
    exact key _ ((h1 x).trans (worldXread_eq x)) j
  · obtain ⟨hA, hB, -⟩ := readCoin_fit x.2.1 x.2.2
    rw [norm_mul, norm_star, APFOne.WorldProc.norm_of_normSq_one _ hA, APFOne.WorldProc.norm_of_normSq_one _ hB,
      mul_one]

theorem for_the_one_world_given_prep_the_joint_fragment_meets_KProcessUnitary_on_rank_four :
    ∃ sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = APFOne.QuarterRaw.quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) ∧
      ∀ (meets : Sit → Sit → Bool)
        (prep : ∀ s, APFSib.MTree.TreeM (APFSib.ResWorld.JAct4 (fun _ => Fin 4) meets)
          (APFSib.ResWorld.jsem4 sem meets) s),
      (∀ s (l : Fin (APFSib.MTree.leafNM (prep s))), ∃ Kh : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        APFSib.MTree.leafKM (prep s) l = APFTarget.kron (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) Kh ∧
        ((meets (APFSib.MTree.leafEndM (prep s) l 0) (APFSib.MTree.leafEndM (prep s) l 2) = true ∧
          meets (APFSib.MTree.leafEndM (prep s) l 1) (APFSib.MTree.leafEndM (prep s) l 3) = true) →
          ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, (Kh *ᵥ v) = c • flatRes (fun _ => 1) (fun _ => 1))) →
      ∀ q : ℝ, 0 < q → q ≤ 1 →
      (∀ s (v : Fin 2 × Fin 2 → ℂ), ∑ l : Fin (APFSib.MTree.leafNM (prep s)),
        (if meets (APFSib.MTree.leafEndM (prep s) l 0) (APFSib.MTree.leafEndM (prep s) l 2) = true ∧
            meets (APFSib.MTree.leafEndM (prep s) l 1) (APFSib.MTree.leafEndM (prep s) l 3) = true then 0
          else APFSib.ResRetry.colWeight (APFSib.MTree.leafKM (prep s) l * APFSib.CZResource.resIn v)) ≤
            (1 - q) * APFSib.ResRetry.startWeight v) →
      (∀ s, APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 →
        APFOne.Chain.EndsIn (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2)
          (prep s)) →
      ∀ s0 : Fin 4 → Sit, APFOne.Parity.par (s0 0).2.2 = APFOne.Parity.par (s0 1).2.2 →
        ∃ R : APFTarget.SoundRep (APFSib.JointFrag.jointFragment sem meets s0), R.n = 4 ∧
          APFTarget.ProcessRep R (APFSib.JointFrag.jointProcs sem meets s0) ∧
          (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
            ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
          APFTarget.KProcessUnitary R (APFSib.JointFrag.jointProcs sem meets s0) := by
  obtain ⟨sem, h0, h1, h2, h3, H⟩ :=
    APFSib.NearCorrThm.for_the_one_world_given_prep_and_readings_the_joint_fragment_meets_KProcessUnitary_on_rank_four
  obtain ⟨rdSide, axis, hc, hax⟩ := the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  have hrd : ∀ (x : Sit) (j : Fin (sem x ((fun _ => (1 : Fin 4)) x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x ((fun _ => (1 : Fin 4)) x)).K j = κ • vecMulVec y (rowAxis (rdSide x j) (axis x)) := fun x j => by
    obtain ⟨κ, h⟩ := hc x j
    exact ⟨κ, _, h⟩
  exact ⟨sem, h0, h1, h2, h3, fun meets prep hprep q hq0 hq1 hq hpe s0 hs0 =>
    H meets prep (fun _ => 1) rdSide axis hprep hrd hax q hq0 hq1 hq hpe s0 hs0⟩

end TheOneWorld

end APFOne.ReadAxisThm
