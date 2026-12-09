/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 316, 2026-11-30; not gated, not reviewed)
name: APFOne_a_helpers_walk_as_a_helper_program_puts_on_its_good_ends_the_stopped_walks_weight_so_holding_one_axis_its_first_coordinate_reaches_any_value
title: A helper's walk as a helper program puts on its good ends the stopped walk's weight; so, holding one axis, a
 helper program brings a helper's first coordinate to any value with weight as near one as asked
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 17:08 Pacific: "proceed". This seat's plan for the walk home (NOTE of
 15:57), step W1; its pass 315 (stopExp, numWalk, the_first_coordinate_reaches_any_value) and this pass's Def
 (walkThen, tellGood, onHelper). Sib's helper programs (row 203: form_act, form_ret, form_congr), her making's weight
 (row 206: raw_transport, sw_scaled, kron_left_scaled, kron_right_scaled, xread_b_half, qsucc_sq_sem), her fair
 x-reading (row 201) and onWay4_two, onWay4_three (row 184). Pass 297's quarterRaw_K and qwKtab_fit.
status: THEOREMS, from the files named.
statement:
 1. onWay4_helper, sw_onHelper: on helper 2 or 3, a map on the four numbers is 1 ⊗ onHelper; a map whose square is c
    times the identity scales every start's weight by c.
 2. quarter_miss_sq, q_sq_sem: each of the quarter word's misses has square a forty-eighth of the identity; so each
    branch has square a twenty-fourth (success) or a forty-eighth (miss).
 3. sw_kron_left, sw_split_b, xread_a_half: the x-reading on the first helper keeps half the weight on the branches
    ending ahead and half on those ending behind, from every start (Sib's xread_b_half for the second).
 4. xread_next_full: the x-reading's next situation, way and context and place.
 5. step_q, step_x, numWalk_step_q, numWalk_step_x: one step of helper 2 or 3, weighted by any function of the next
    situation, leaves numWalk's step times the start's weight.
 6. walkThen_succ, walk_weight: for helper 2 or 3, if Q has from every situation a form whose carriers stay and whose
    good ends weigh at least f of helper i's situation, then the walk by pol, stopped where stop holds, for n steps,
    then Q, has such a form whose good ends weigh at least the stopped expectation of f after n steps.
 7. tellGood_form: telling whether helper i's situation is good has one path, weighing the indicator.
 8. the_helpers_first_coordinate_reaches_any_value: for row 173's instruments 1 and 2, helper 2 or 3, every value
    P0, every situation and every ε > 0, a level R and a number of steps give the walk holding the second axis,
    stopped at P0 or at distance R, then telling whether the first coordinate is P0, a form whose carriers stay and
    whose ends told true weigh at least (1 - ε) times every start's weight.
note: This is step W1 of the plan, with W2 delivered as a helper program. Steps W3 to W5 remain. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheWalkOfAHelperAsAHelperProgramByAChoiceStoppedWhereAConditionHoldsThenAProgramAndTheEndToldWhetherItIsGood
import Theorems.Thm_APFSib_for_the_one_world_the_making_succeeds_with_weight_at_least_a_hundred_and_eighth_where_the_helpers_stand_at_one_place_and_context_and_tells_flat_resources
import Theorems.Thm_APFOne_a_walk_kept_on_average_with_a_way_out_reaches_its_target_with_weight_as_near_one_as_asked_and_holding_one_axis_a_numbers_first_coordinate_reaches_any_value

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.ResRetry APFSib.HelperProg APFSib.HelperProgThm APFSib.MakeWeightThm APFOne.Walks APFOne.WalkProg APFOne.WalkThm

namespace APFOne.WalkProgThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

theorem onWay4_helper (i : Fin 4) (hi : i = 2 ∨ i = 3) (K : M2) :
    onWay4 i K = APFTarget.kron (1 : M4) (onHelper i K) := by
  rcases hi with rfl | rfl
  · rw [onWay4_two]; simp [onHelper]
  · rw [onWay4_three]; simp [onHelper]

theorem sw_onHelper (i : Fin 4) (hi : i = 2 ∨ i = 3) (K : M2) (c : ℝ) (hK : Kᴴ * K = (c : ℂ) • 1)
    (v : Fin 2 × Fin 2 → ℂ) : startWeight (onHelper i K *ᵥ v) = c * startWeight v := by
  rcases hi with rfl | rfl
  · simp only [onHelper, if_true]; exact sw_scaled _ _ (kron_left_scaled _ _ hK) v
  · simp only [onHelper, show ¬ ((3 : Fin 4) = 2) by decide, if_false]
    exact sw_scaled _ _ (kron_right_scaled _ _ hK) v

section Quarter

open APFSib.Steering APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFSib.FrameThm

theorem quarter_miss_sq (x : Sit) (i : Fin 16) :
    ((quarterRaw x).K (Fin.natAdd 16 i))ᴴ * (quarterRaw x).K (Fin.natAdd 16 i) = ((1 / 48 : ℝ) : ℂ) • 1 := by
  obtain ⟨m, hm⟩ := quarterRaw_K x
  obtain ⟨-, -, -, -, -, -, -, -, hM, -, -, -⟩ := qwKtab_fit x.2.1 (x.2.2.x % 2) (x.2.2.y % 2)
    (Int.emod_two_eq_zero_or_one _) (Int.emod_two_eq_zero_or_one _)
  rw [hm, smul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM i]
  have hcc : star (scale 48 * Complex.I ^ m (Fin.natAdd 16 i)) * (scale 48 * Complex.I ^ m (Fin.natAdd 16 i)) =
      ((1 / 48 : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_mul,
      APFOne.QuarterRaw.normSq_scale' 48 (by norm_num), map_pow, Complex.normSq_I, one_pow]
    push_cast; ring
  rw [hcc]

theorem q_sq_sem (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (x : Sit) (j : Fin (sem x 2).n) :
    ((sem x 2).K j)ᴴ * (sem x 2).K j = (((if j.val < 16 then 1 / 24 else 1 / 48 : ℝ)) : ℂ) • 1 := by
  split_ifs with hj
  · exact qsucc_sq_sem sem h2 x j hj
  · obtain ⟨e, hK⟩ := raw_transport (sem x 2) (quarterRaw x) (h2 x)
    rw [(hK j).1]
    have hn : (sem x 2).n = 32 := e
    have hlt : j.val - 16 < 16 := by have := j.isLt; omega
    have : Fin.cast e j = Fin.natAdd 16 (⟨j.val - 16, hlt⟩ : Fin 16) := Fin.ext (by simp; omega)
    rw [this]
    exact quarter_miss_sq x _

end Quarter

theorem sw_kron_left (K : M2) (w : Fin 2 × Fin 2 → ℂ) :
    startWeight (APFTarget.kron K (1 : M2) *ᵥ w) =
      ∑ b : Fin 2, ∑ i, Complex.normSq ((K *ᵥ fun a => w (a, b)) i) := by
  simp only [startWeight, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun i _ => ?_))
  congr 1
  simp only [Matrix.mulVec, dotProduct, APFTarget.kron, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases b <;> simp

theorem sw_split_b (w : Fin 2 × Fin 2 → ℂ) :
    startWeight w = ∑ b : Fin 2, (Complex.normSq (w (0, b)) + Complex.normSq (w (1, b))) := by
  simp only [startWeight, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

section XRead

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFBridge

theorem xread_a_half (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (y : Sit) (w : Fin 2 × Fin 2 → ℂ) :
    (∑ j : Fin (sem y 1).n, if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then
      startWeight (APFTarget.kron ((sem y 1).K j) (1 : M2) *ᵥ w) else 0) = 1 / 2 * startWeight w ∧
    (∑ j : Fin (sem y 1).n, if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then 0 else
      startWeight (APFTarget.kron ((sem y 1).K j) (1 : M2) *ᵥ w)) = 1 / 2 * startWeight w := by
  obtain ⟨hA, hB, -⟩ := APFSib.WorldJoin.readCoin_fit y.2.1 y.2.2
  have hr : Complex.normSq (scale 8) = 1 / 8 := APFOne.QuarterRaw.normSq_scale' 8 (by norm_num)
  set R := xreadRaw (y.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (y.2.1 + 1)) (qAxis y.2.1)
    (APFOne.TubeForm.tubeFormLinks (qAxis y.2.1)) y.2.2 (readCoin y.2.1 y.2.2) (scale 8)
    (fun q => (y.1, y.2.1 + 1, q)) with hR
  obtain ⟨e, hK⟩ := raw_transport (sem y 1) R ((h1 y).trans (worldXread_eq y))
  have H := fun b : Fin 2 => APFSib.XFairThm.xread_ahead_behind_half (y.2.1 + 1) (qAxis y.2.1)
    (APFOne.TubeForm.tubeFormLinks (y.2.1 + 1)) (APFOne.TubeForm.tubeFormLinks (qAxis y.2.1)) y.2.2
    (readCoin y.2.1 y.2.2) (scale 8) (fun q => (y.1, y.2.1 + 1, q)) hA hB hr (fun a => w (a, b))
  have tr : ∀ f : ℕ → M2 → ℝ, (∑ j : Fin (sem y 1).n, f j.val ((sem y 1).K j)) =
      ∑ j : Fin 8, f j.val (R.K j) := by
    intro f
    refine Fintype.sum_equiv (finCongr e) _ _ (fun j => ?_)
    rw [(hK j).1]
    rfl
  have H0 := H 0
  have H1 := H 1
  simp only [Fin.sum_univ_two] at H0 H1
  constructor
  · rw [tr (fun k K => if k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5 then startWeight (APFTarget.kron K (1 : M2) *ᵥ w) else 0)]
    simp only [Fin.sum_univ_eight, sw_kron_left]
    norm_num
    rw [sw_split_b, Fin.sum_univ_two]
    linarith [H0.1, H1.1]
  · rw [tr (fun k K => if k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5 then 0 else startWeight (APFTarget.kron K (1 : M2) *ᵥ w))]
    simp only [Fin.sum_univ_eight, sw_kron_left]
    norm_num
    rw [sw_split_b, Fin.sum_univ_two]
    linarith [H0.2, H1.2]

theorem xread_next_full (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (x : Sit) (j : Fin (sem x 1).n) :
    (sem x 1).next j = if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then
      (x.1, x.2.1 + 1, ahead (x.2.1 + 1) x.2.2) else (x.1, x.2.1 + 1, behind (x.2.1 + 1) x.2.2) := by
  set R := xreadRaw (x.2.1 + 1) (APFOne.TubeForm.tubeFormLinks (x.2.1 + 1)) (qAxis x.2.1)
    (APFOne.TubeForm.tubeFormLinks (qAxis x.2.1)) x.2.2 (readCoin x.2.1 x.2.2) (scale 8)
    (fun q => (x.1, x.2.1 + 1, q)) with hR
  obtain ⟨e, hK⟩ := raw_transport (sem x 1) R ((h1 x).trans (worldXread_eq x))
  have hR8 : ∀ k : Fin 8, R.next k = if k.val = 0 ∨ k.val = 1 ∨ k.val = 4 ∨ k.val = 5 then
      (x.1, x.2.1 + 1, ahead (x.2.1 + 1) x.2.2) else (x.1, x.2.1 + 1, behind (x.2.1 + 1) x.2.2) := by
    intro k; fin_cases k <;> rfl
  rw [(hK j).2]
  exact hR8 (Fin.cast e j)

end XRead

section Steps

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

theorem step_q (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (i : Fin 4) (hi : i = 2 ∨ i = 3) (g : Sit → ℝ) (y : Sit) (v : Fin 2 × Fin 2 → ℂ) :
    ∑ j : Fin (sem y 2).n, g ((sem y 2).next j) * startWeight (onHelper i ((sem y 2).K j) *ᵥ v) =
      (∑ j : Fin 32, (if j.val < 16 then 1 / 24 else 1 / 48) * g (quarterNext y j)) * startWeight v := by
  obtain ⟨e, hK⟩ := raw_transport (sem y 2) (quarterRaw y) (h2 y)
  have e1 : ∀ j : Fin (sem y 2).n, g ((sem y 2).next j) * startWeight (onHelper i ((sem y 2).K j) *ᵥ v) =
      ((if (Fin.cast e j).val < 16 then 1 / 24 else 1 / 48) * g (quarterNext y (Fin.cast e j))) * startWeight v := by
    intro j
    rw [sw_onHelper i hi _ _ (q_sq_sem sem h2 y j), (hK j).2,
      show (quarterRaw y).next (Fin.cast e j) = quarterNext y (Fin.cast e j) from rfl]
    show _ = ((if j.val < 16 then (1 : ℝ) / 24 else 1 / 48) * g (quarterNext y (Fin.cast e j))) * startWeight v
    ring
  simp only [e1]
  rw [← Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (finCongr e) _ _ (fun j => rfl)

theorem step_x (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (i : Fin 4) (hi : i = 2 ∨ i = 3) (g : Sit → ℝ) (y : Sit) (v : Fin 2 × Fin 2 → ℂ) :
    ∑ j : Fin (sem y 1).n, g ((sem y 1).next j) * startWeight (onHelper i ((sem y 1).K j) *ᵥ v) =
      (1 / 2 * g (y.1, y.2.1 + 1, ahead (y.2.1 + 1) y.2.2) + 1 / 2 * g (y.1, y.2.1 + 1, behind (y.2.1 + 1) y.2.2))
        * startWeight v := by
  have hh : (∑ j : Fin (sem y 1).n, if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then
      startWeight (onHelper i ((sem y 1).K j) *ᵥ v) else 0) = 1 / 2 * startWeight v ∧
      (∑ j : Fin (sem y 1).n, if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then 0 else
      startWeight (onHelper i ((sem y 1).K j) *ᵥ v)) = 1 / 2 * startWeight v := by
    rcases hi with rfl | rfl
    · simp only [onHelper, if_true]; exact xread_a_half sem h1 y v
    · simp only [onHelper, show ¬ ((3 : Fin 4) = 2) by decide, if_false]; exact xread_b_half sem h1 y v
  have e1 : ∀ j : Fin (sem y 1).n, g ((sem y 1).next j) * startWeight (onHelper i ((sem y 1).K j) *ᵥ v) =
      g (y.1, y.2.1 + 1, ahead (y.2.1 + 1) y.2.2) * (if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then
        startWeight (onHelper i ((sem y 1).K j) *ᵥ v) else 0) +
      g (y.1, y.2.1 + 1, behind (y.2.1 + 1) y.2.2) * (if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then 0 else
        startWeight (onHelper i ((sem y 1).K j) *ᵥ v)) := by
    intro j
    rw [xread_next_full sem h1 y j]
    split_ifs <;> ring
  simp only [e1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hh.1, hh.2]
  ring

theorem numWalk_step_q (pol : Sit → Bool) (g : Sit → ℝ) (y : Sit) (hp : pol y = true) :
    ∑ j : Fin 32, (numWalk pol).w y j * g ((numWalk pol).nx y j) =
      ∑ j : Fin 32, (if j.val < 16 then 1 / 24 else 1 / 48) * g (quarterNext y j) := by
  simp only [numWalk, hp, if_true]

theorem numWalk_step_x (pol : Sit → Bool) (g : Sit → ℝ) (y : Sit) (hp : pol y = false) :
    ∑ j : Fin 32, (numWalk pol).w y j * g ((numWalk pol).nx y j) =
      1 / 2 * g (y.1, y.2.1 + 1, ahead (y.2.1 + 1) y.2.2) + 1 / 2 * g (y.1, y.2.1 + 1, behind (y.2.1 + 1) y.2.2) := by
  simp [numWalk, hp, Fin.sum_univ_succ]

end Steps

section Walk

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

theorem walkThen_succ (sem : (s : Sit) → Fin 4 → Inst Sit) (meets : Sit → Sit → Bool) (pol stop : Sit → Bool)
    (i : Fin 4) (Q : HProg sem meets Bool) (n : ℕ) (kc : Bool → ∀ s, TreeM (JAct4 (fun _ : Sit => Fin 4) meets)
      (jsem4 sem meets) s) (s : Fin 4 → Sit) :
    walkThen sem meets pol stop i Q (n + 1) kc s = if stop (s i) = true then Q kc s else
      if pol (s i) = true then hact i (fun _ => (2 : Fin 4)) (fun _ _ => walkThen sem meets pol stop i Q n) kc s
      else hact i (fun _ => (1 : Fin 4)) (fun _ _ => walkThen sem meets pol stop i Q n) kc s := rfl

/-- **The walk's weight.** For helper 2 or 3: if `Q` has from every situation a form whose carriers stay and whose
good ends weigh at least `f` of helper `i`'s situation, the walk by `pol`, stopped where `stop` holds, for `n` steps, then
`Q`, has such a form whose good ends weigh at least the stopped expectation of `f` after `n` steps. -/
theorem walk_weight (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (pol stop : Sit → Bool) (i : Fin 4) (hi : i = 2 ∨ i = 3)
    (Q : HProg sem meets Bool) (f : Sit → ℝ)
    (hQ : ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt Q s ι tag endS K ∧ (∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) ∧
      ∀ v, f (s i) * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0)
    (n : ℕ) (s : Fin 4 → Sit) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt (walkThen sem meets pol stop i Q n) s ι tag endS K ∧ (∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) ∧
      ∀ v, stopExp (numWalk pol) stop f n (s i) * startWeight v ≤
        ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
  have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have hi1 : i ≠ 1 := by rcases hi with rfl | rfl <;> decide
  induction n generalizing s with
  | zero => exact hQ s
  | succ n ih =>
    choose ι hι tag endS K hF hS hW using ih
    by_cases hst : stop (s i) = true
    · obtain ⟨ι0, h0, tag0, endS0, K0, hF0, hS0, hW0⟩ := hQ s
      refine ⟨ι0, h0, tag0, endS0, K0, form_congr _ _ s (fun kc => ?_) _ _ _ _ hF0, hS0, fun v => ?_⟩
      · rw [walkThen_succ, if_pos hst]
      · rw [stopExp_succ, if_pos hst]; exact hW0 v
    · have hst' : stop (s i) = false := by simpa using hst
      have hstay : ∀ (a : Fin 4) (j : Fin (sem (s i) a).n) (p : ι (Function.update s i ((sem (s i) a).next j))),
          endS _ p 0 = s 0 ∧ endS _ p 1 = s 1 := by
        intro a j p
        obtain ⟨e0, e1⟩ := hS _ p
        rw [e0, e1, Function.update_of_ne (Ne.symm hi0), Function.update_of_ne (Ne.symm hi1)]
        exact ⟨rfl, rfl⟩
      have hsum : ∀ (a : Fin 4) (v : Fin 2 × Fin 2 → ℂ),
          ∑ j : Fin (sem (s i) a).n, stopExp (numWalk pol) stop f n ((sem (s i) a).next j) *
            startWeight (onHelper i ((sem (s i) a).K j) *ᵥ v) ≤
          ∑ x : (Σ j : Fin (sem (s i) a).n, ι (Function.update s i ((sem (s i) a).next j))),
            if tag _ x.2 = true then startWeight ((K _ x.2 * onHelper i ((sem (s i) a).K x.1)) *ᵥ v) else 0 := by
        intro a v
        rw [Fintype.sum_sigma]
        refine Finset.sum_le_sum (fun j _ => ?_)
        have := hW (Function.update s i ((sem (s i) a).next j)) (onHelper i ((sem (s i) a).K j) *ᵥ v)
        rw [Function.update_self] at this
        refine this.trans (le_of_eq (Finset.sum_congr rfl (fun p _ => ?_)))
        rw [Matrix.mulVec_mulVec]
      by_cases hp : pol (s i) = true
      · refine ⟨Σ j : Fin (sem (s i) 2).n, ι (Function.update s i ((sem (s i) 2).next j)), inferInstance,
          fun x => tag _ x.2, fun x => endS _ x.2, fun x => K _ x.2 * onHelper i ((sem (s i) 2).K x.1),
          form_congr _ _ s (fun kc => by rw [walkThen_succ, if_neg hst, if_pos hp]) _ _ _ _
            (form_act i (fun _ => (2 : Fin 4)) (fun _ _ => walkThen sem meets pol stop i Q n) s
              (fun j => onHelper i ((sem (s i) 2).K j)) (fun j => onWay4_helper i hi _) _ _ _ _
              (fun j => hF _)), fun x => hstay 2 x.1 x.2, fun v => ?_⟩
        refine le_trans (le_of_eq ?_) (hsum 2 v)
        rw [step_q sem h2 i hi, stopExp_succ, if_neg (by simp [hst'])]
        exact congrArg (· * startWeight v) (numWalk_step_q pol _ _ hp)
      · have hp' : pol (s i) = false := by simpa using hp
        refine ⟨Σ j : Fin (sem (s i) 1).n, ι (Function.update s i ((sem (s i) 1).next j)), inferInstance,
          fun x => tag _ x.2, fun x => endS _ x.2, fun x => K _ x.2 * onHelper i ((sem (s i) 1).K x.1),
          form_congr _ _ s (fun kc => by rw [walkThen_succ, if_neg hst, if_neg hp]) _ _ _ _
            (form_act i (fun _ => (1 : Fin 4)) (fun _ _ => walkThen sem meets pol stop i Q n) s
              (fun j => onHelper i ((sem (s i) 1).K j)) (fun j => onWay4_helper i hi _) _ _ _ _
              (fun j => hF _)), fun x => hstay 1 x.1 x.2, fun v => ?_⟩
        refine le_trans (le_of_eq ?_) (hsum 1 v)
        rw [step_x sem h1 i hi, stopExp_succ, if_neg (by simp [hst'])]
        exact congrArg (· * startWeight v) (numWalk_step_x pol _ _ hp')

theorem tellGood_form (sem : (s : Sit) → Fin 4 → Inst Sit) (meets : Sit → Sit → Bool) (good : Sit → Bool)
    (i : Fin 4) (s : Fin 4 → Sit) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt (tellGood sem meets good i) s ι tag endS K ∧ (∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) ∧
      ∀ v, ind good (s i) * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
  refine ⟨Unit, inferInstance, fun _ => good (s i), fun _ => s, fun _ => 1,
    form_congr _ _ s (fun kc => rfl) _ _ _ _ (form_ret (good (s i)) s), fun _ => ⟨rfl, rfl⟩, fun v => ?_⟩
  simp only [ind, Finset.univ_unique, Finset.sum_singleton, Matrix.one_mulVec]
  split_ifs <;> simp

/-- **Holding the second axis, a helper program brings helper `i`'s first coordinate to any value.** For every
value, situation and `ε > 0`, the walk holding the second axis, stopped at the value or at a level, then telling
whether the first coordinate is the value, has a form whose carriers stay and whose ends told true weigh at least
`1 - ε` of every start. -/
theorem the_helpers_first_coordinate_reaches_any_value (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (i : Fin 4) (hi : i = 2 ∨ i = 3) (P0 : ℤ) (s : Fin 4 → Sit) (ε : ℝ) (hε : 0 < ε) :
    ∃ (R : ℝ) (n : ℕ) (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt (walkThen sem meets (holdPol 1)
        (fun y => decide (y.2.2.x = P0) || decide (R ≤ |((y.2.2.x - P0 : ℤ) : ℝ)|)) i
        (tellGood sem meets (fun y => decide (y.2.2.x = P0)) i) n) s ι tag endS K ∧
      (∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) ∧
      ∀ v, (1 - ε) * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0 := by
  obtain ⟨R, n, hRn⟩ := the_first_coordinate_reaches_any_value P0 (s i) ε hε
  obtain ⟨ι, hι, tag, endS, K, hF, hS, hW⟩ := walk_weight sem h1 h2 meets (holdPol 1) _ i hi
    (tellGood sem meets (fun y => decide (y.2.2.x = P0)) i) (ind (fun y => decide (y.2.2.x = P0)))
    (tellGood_form sem meets _ i) n s
  exact ⟨R, n, ι, hι, tag, endS, K, hF, hS, fun v => le_trans
    (mul_le_mul_of_nonneg_right hRn (APFOne.ChainThm.sw_nonneg v)) (hW v)⟩

end Walk

end APFOne.WalkProgThm
