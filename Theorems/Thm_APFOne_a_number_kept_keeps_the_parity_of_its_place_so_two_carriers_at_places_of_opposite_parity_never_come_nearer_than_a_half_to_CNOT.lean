/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 308, 2026-11-30; not gated, not reviewed)
name: APFOne_a_number_kept_keeps_the_parity_of_its_place_so_two_carriers_at_places_of_opposite_parity_never_come_nearer_than_a_half_to_CNOT
title: A number kept keeps the parity of its place; so two carriers at places of opposite parity, whose ways meet only
 at one place, never come nearer than a half to CNOT
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 09:26 Pacific: "proceed", to this seat's proposal of 09:25 (type the
 parity law and its consequence), after his word of 09:17: "those assumptions can be derived". The ruling of
 2026-11-19 (two ways meet only at the same place with the same heading). The one world's raw instruments and their
 shapes (APFSib.WorldInst, APFSib.WorldJoin, APFSib.WeakGadget, APFOne.QuarterRaw: qwBranch's 96 rows; Sib's
 xread_K0 to xread_K7, rows). Sib's world of two pairs with meetings and its ground (row 181). This seat's CNOT (row
 179) and pass 305's world (the_one_world_meets_the_far_end_as_ruled, for the sem).
status: PROVED, from the files named, with no hypothesis beyond the predicate MeetsAtOnePlace, which asks less than
 the 11-19 ruling asks of a meeting.
statement: in words.
 1. (qw_success_even, quarterRaw_keeps, worldGadget_keeps, worldWeak_keeps, worldXread_keeps, xreadRaw_keeps,
    world_keeps) At every situation, every branch of each of the one world's four instruments either ends at a place of
    the same parity, x + y + z mod 2, or has a branch map of rank one: the quarter word's successes move by two
    coordinates and its misses stay, the gadgets end where they began, and the x-reading's eight maps are rows.
 2. (onWay_mul_apply, split_onWay, split_rank_one, split_meet) A map from the two carriers into the three numbers that
    is a product across a split of the numbers stays one after any map on one number, after a map of rank one on a
    number with that number moved to either side, and after a meeting of two numbers on one side.
 3. (split_step, split_leaves) So, sides set by parity, every leaf of a tree of the world of two pairs with meetings
    whose meetings are at one place carries such a product to such a product, when every instrument keeps parity or
    is of rank one.
 4. (split_helperIn) With the carriers at places of opposite parity, the helper prepared at both sides is such a
    product.
 5. (wit_bound, overlap_bound_FF to _TT, cs4, cs4e) The squared overlap with CNOT of the carriers' map of such a
    product is at most twice its squared size, on every split.
 6. (wit_one, wit_sum, wit_kraus, wit_cnot, kraus_sq_sum) The CNOT witness of a channel of Kraus maps summing to one is
    the sum of their squared overlaps, at most twice four; of CNOT's own channel it is sixteen.
 7. (across_parity_the_witness_is_at_most_eight, wit_re_of_near,
    across_parity_no_tree_comes_nearer_than_a_half_to_CNOT) So with the carriers at places of opposite parity, every
    such tree's channel on the two carriers has CNOT witness at most eight; and if, on every matrix unit, each entry
    of its image differs from CNOT's image by less than ε in real and in imaginary part, then ε is at least a half.
 8. (the_one_world_keeps_the_parity_of_a_kept_number_and_across_parity_its_pairs_never_come_near_CNOT) For pass
    305's sem of the one world, all of the above.
note: The x-reading changes parity and erases the number it reads; nothing else changes parity. This answers (R2)'s
 first half in the negative where the carriers' places differ in parity: the meeting world's processes there do not
 approach CNOT, so the far end on rank four is to be asked only where the carriers share a parity. Whether ways of
 one parity can always be brought to one place with chance near one is not addressed. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ThePlacesParityTreesWhoseMeetingsAreAtOnePlaceAProductAcrossASplitOfTheNumbersAndTheCNOTWitness
import Definitions.Def_APFOne_TheQuarterWordsRawInstrumentAtEverySituationItsBranchesTheirMapsTheirNextSituationsAndTheMapsAtTheClassPlaces
import Definitions.Def_APFTarget_TwoReadingsOfSaturationTheClosureReadingAndTheGaussianRationalReadingAndTheStrongTargetHeldToTheClosureReading
import Theorems.Thm_APFSib_at_every_situation_either_way_carrying_the_one_worlds_clean_gadget_and_x_reading_have_the_turns_and_readings_shapes_and_with_a_quarter_instrument_give_the_effect_and_state_parts
import Theorems.Thm_APFSib_at_every_situation_the_one_worlds_weak_gadget_with_the_partner_held_raw_in_a_coin_of_weights_one_to_two_sums_to_one_and_reads_the_carriers_sides_a_third_to_two_thirds
import Theorems.Thm_APFSib_the_world_of_two_pairs_with_meetings_has_complete_instruments_its_process_trees_give_the_carriers_maps_summing_to_one_and_act_on_the_joint_through_them
import Theorems.Thm_APFOne_a_process_tree_acts_on_a_mixture_through_the_operators_along_its_leaves_and_at_every_situation_the_one_world_meets_the_far_end_as_ruled

set_option autoImplicit false

open Matrix APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.MeetWorld APFOne.Parity

namespace APFOne.ParityThm

theorem rank_one_of_row1 (M : Matrix (Fin 2) (Fin 2) ℂ) (h0 : M 1 0 = 0) (h1 : M 1 1 = 0) :
    ∃ u v : Fin 2 → ℂ, M = Matrix.of fun a b => u a * v b := by
  refine ⟨![1, 0], ![M 0 0, M 0 1], ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h0, h1]

theorem rank_one_of_row0 (M : Matrix (Fin 2) (Fin 2) ℂ) (h0 : M 0 0 = 0) (h1 : M 0 1 = 0) :
    ∃ u v : Fin 2 → ℂ, M = Matrix.of fun a b => u a * v b := by
  refine ⟨![0, 1], ![M 1 0, M 1 1], ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h0, h1]

theorem par_vadd (p a : V3) : par (APFOne.TubeForm.vadd p a) = par p + par a := by
  simp [par, APFOne.TubeForm.vadd]; ring

theorem qw_success_even (c : Fin 3) (j : Fin 32) (h : (APFOne.QuarterRaw.qwBranch c j).1 = true) :
    par (APFOne.QuarterRaw.qwBranch c j).2.2.1 = 0 := by
  fin_cases c <;> fin_cases j <;> simp_all [APFOne.QuarterRaw.qwBranch, par] <;> decide

theorem gadgetRaw_keeps (k : Fin 3) (l : V3 → ZMod 4) (p : V3) (w : Num4) (r : ℂ) (s : Sit) :
    KeepsParity (gadgetRaw k l p w r s) s := fun _ => Or.inl rfl

theorem worldGadget_keeps (s : Sit) : KeepsParity (APFSib.WorldJoin.worldGadget s) s := by
  rw [APFSib.WorldJoin.worldGadget_eq]
  exact gadgetRaw_keeps _ _ _ _ _ _

theorem worldWeak_keeps (s : Sit) : KeepsParity (APFSib.WeakGadget.worldWeak s) s := by
  rw [APFSib.WeakGadget.worldWeak_eq]
  exact gadgetRaw_keeps _ _ _ _ _ _

theorem quarterRaw_keeps (s : Sit) : KeepsParity (APFOne.QuarterRaw.quarterRaw s) s := by
  intro j
  left
  show par (APFOne.QuarterRaw.quarterNext s j).2.2 = par s.2.2
  unfold APFOne.QuarterRaw.quarterNext
  split_ifs with h
  · rw [par_vadd, qw_success_even _ _ h, add_zero]
  · rfl

theorem xreadRaw_keeps {S : Type} (k1 : Fin 3) (l1 : V3 → ZMod 4) (k2 : Fin 3) (l2 : V3 → ZMod 4) (p : V3)
    (w : Num4) (r : ℂ) (nxt : V3 → S) (j : Fin 8) :
    ∃ u v : Fin 2 → ℂ, (xreadRaw k1 l1 k2 l2 p w r nxt).K j = Matrix.of fun a b => u a * v b := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := xreadRaw_K k1 k2 l1 l2 p w r nxt
  have e0 : ∃ u v : Fin 2 → ℂ, (xreadRaw k1 l1 k2 l2 p w r nxt).K (0 : Fin 8) = Matrix.of fun a b => u a * v b := by
    rw [h0, xread_K0, smul_smul]
    exact rank_one_of_row1 _ (by simp) (by simp)
  have e1 : ∃ u v : Fin 2 → ℂ, (xreadRaw k1 l1 k2 l2 p w r nxt).K (1 : Fin 8) = Matrix.of fun a b => u a * v b := by
    rw [h1, xread_K1, smul_smul]
    exact rank_one_of_row1 _ (by simp) (by simp)
  have e2 : ∃ u v : Fin 2 → ℂ, (xreadRaw k1 l1 k2 l2 p w r nxt).K (2 : Fin 8) = Matrix.of fun a b => u a * v b := by
    rw [h2, xread_K2, smul_smul]
    exact rank_one_of_row0 _ (by simp) (by simp)
  have e3 : ∃ u v : Fin 2 → ℂ, (xreadRaw k1 l1 k2 l2 p w r nxt).K (3 : Fin 8) = Matrix.of fun a b => u a * v b := by
    rw [h3, xread_K3, smul_smul]
    exact rank_one_of_row0 _ (by simp) (by simp)
  have e4 : ∃ u v : Fin 2 → ℂ, (xreadRaw k1 l1 k2 l2 p w r nxt).K (4 : Fin 8) = Matrix.of fun a b => u a * v b := by
    rw [h4, xread_K4, smul_smul]
    exact rank_one_of_row1 _ (by simp) (by simp)
  have e5 : ∃ u v : Fin 2 → ℂ, (xreadRaw k1 l1 k2 l2 p w r nxt).K (5 : Fin 8) = Matrix.of fun a b => u a * v b := by
    rw [h5, xread_K5, smul_smul]
    exact rank_one_of_row1 _ (by simp) (by simp)
  have e6 : ∃ u v : Fin 2 → ℂ, (xreadRaw k1 l1 k2 l2 p w r nxt).K (6 : Fin 8) = Matrix.of fun a b => u a * v b := by
    rw [h6, xread_K6, smul_smul]
    exact rank_one_of_row0 _ (by simp) (by simp)
  have e7 : ∃ u v : Fin 2 → ℂ, (xreadRaw k1 l1 k2 l2 p w r nxt).K (7 : Fin 8) = Matrix.of fun a b => u a * v b := by
    rw [h7, xread_K7, smul_smul]
    exact rank_one_of_row0 _ (by simp) (by simp)
  fin_cases j
  exacts [e0, e1, e2, e3, e4, e5, e6, e7]

theorem worldXread_keeps (s : Sit) : KeepsParity (APFSib.WorldJoin.worldXread s) s := by
  rw [APFSib.WorldJoin.worldXread_eq]
  exact fun j => Or.inr (xreadRaw_keeps _ _ _ _ _ _ _ _ j)


theorem onWay_mul_apply (i : Fin 3) (K : Matrix (Fin 2) (Fin 2) ℂ) (N : Matrix W3 (Fin 2 × Fin 2) ℂ)
    (x : W3) (y : Fin 2 × Fin 2) :
    (onWay i K * N) x y = ∑ b, K (side i x) b * N (setSide i x b) y := by
  obtain ⟨⟨x0, x1⟩, x2⟩ := x
  simp only [Matrix.mul_apply, onWay, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
    simp [side, setSide, Fin.forall_fin_succ]

theorem side_setSide (i : Fin 3) (x : W3) (b : Fin 2) : side i (setSide i x b) = b := by
  fin_cases i <;> simp [side, setSide]

theorem side_setSide_ne (i k : Fin 3) (x : W3) (b : Fin 2) (h : k ≠ i) : side k (setSide i x b) = side k x := by
  fin_cases i <;> fin_cases k <;> simp_all [side, setSide]

theorem meetK_mul_apply (i j : Fin 3) (b : Bool) (N : Matrix W3 (Fin 2 × Fin 2) ℂ) (x : W3) (y : Fin 2 × Fin 2) :
    (meetK i j b * N) x y = (if decide (side i x = side j x) = b then 1 else 0) * N x y := by
  simp [meetK, Matrix.diagonal_mul]

theorem setSide_agree (σ : Fin 3 → Bool) (g : Bool) (i : Fin 3) (x x' : W3) (b : Fin 2)
    (h : ∀ k, σ k = g → k ≠ i → side k x = side k x') :
    ∀ k, σ k = g → side k (setSide i x b) = side k (setSide i x' b) := by
  intro k hk
  by_cases hki : k = i
  · subst hki
    rw [side_setSide, side_setSide]
  · rw [side_setSide_ne _ _ _ _ hki, side_setSide_ne _ _ _ _ hki]
    exact h k hk hki

theorem setSide_off (σ : Fin 3 → Bool) (g : Bool) (i : Fin 3) (hi : σ i ≠ g) (x : W3) (b : Fin 2) :
    ∀ k, σ k = g → side k (setSide i x b) = side k x := by
  intro k hk
  have hki : k ≠ i := by
    rintro rfl
    exact hi hk
  exact side_setSide_ne _ _ _ _ hki

theorem split_onWay (σ : Fin 3 → Bool) (N : Matrix W3 (Fin 2 × Fin 2) ℂ) (i : Fin 3)
    (K : Matrix (Fin 2) (Fin 2) ℂ) (h : SplitBy σ N) : SplitBy σ (onWay i K * N) := by
  obtain ⟨F, G, hN, hF, hG⟩ := h
  cases hσ : σ i
  · refine ⟨fun x y => ∑ b, K (side i x) b * F (setSide i x b) y, G, ?_, ?_, hG⟩
    · intro x y
      rw [onWay_mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hN, hG (setSide i x b) y x y (setSide_off σ true i (by rw [hσ]; decide) x b) rfl]
      ring
    · intro x y x' y' hx hy
      have hi : side i x = side i x' := hx i hσ
      simp only [hi]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hF _ y _ y' (setSide_agree σ false i x x' b (fun k hk _ => hx k hk)) hy]
  · refine ⟨F, fun x y => ∑ b, K (side i x) b * G (setSide i x b) y, ?_, hF, ?_⟩
    · intro x y
      rw [onWay_mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hN, hF (setSide i x b) y x y (setSide_off σ false i (by rw [hσ]; decide) x b) rfl]
      ring
    · intro x y x' y' hx hy
      have hi : side i x = side i x' := hx i hσ
      simp only [hi]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hG _ y _ y' (setSide_agree σ true i x x' b (fun k hk _ => hx k hk)) hy]

theorem split_meet (σ : Fin 3 → Bool) (N : Matrix W3 (Fin 2 × Fin 2) ℂ) (i j : Fin 3) (b : Bool)
    (hij : σ i = σ j) (h : SplitBy σ N) : SplitBy σ (meetK i j b * N) := by
  obtain ⟨F, G, hN, hF, hG⟩ := h
  cases hσ : σ i
  · refine ⟨fun x y => (if decide (side i x = side j x) = b then 1 else 0) * F x y, G, ?_, ?_, hG⟩
    · intro x y
      rw [meetK_mul_apply, hN, mul_assoc]
    · intro x y x' y' hx hy
      show (if decide (side i x = side j x) = b then 1 else 0) * F x y =
        (if decide (side i x' = side j x') = b then 1 else 0) * F x' y'
      rw [hx i hσ, hx j (hij ▸ hσ), hF x y x' y' hx hy]
  · refine ⟨F, fun x y => (if decide (side i x = side j x) = b then 1 else 0) * G x y, ?_, hF, ?_⟩
    · intro x y
      rw [meetK_mul_apply, hN]
      ring
    · intro x y x' y' hx hy
      show (if decide (side i x = side j x) = b then 1 else 0) * G x y =
        (if decide (side i x' = side j x') = b then 1 else 0) * G x' y'
      rw [hx i hσ, hx j (hij ▸ hσ), hG x y x' y' hx hy]

theorem update_eq_of_ne (σ : Fin 3 → Bool) (i k : Fin 3) (g : Bool) (h : k ≠ i) : Function.update σ i g k = σ k :=
  Function.update_of_ne h g σ

theorem split_rank_one (σ : Fin 3 → Bool) (N : Matrix W3 (Fin 2 × Fin 2) ℂ) (i : Fin 3) (u v : Fin 2 → ℂ)
    (g : Bool) (h : SplitBy σ N) :
    SplitBy (Function.update σ i g) (onWay i (Matrix.of fun a b => u a * v b) * N) := by
  obtain ⟨F, G, hN, hF, hG⟩ := h
  have hgi : Function.update σ i g i = g := Function.update_self i g σ
  -- the agreement on the updated split gives agreement on the old one away from i
  have back : ∀ (c : Bool) (x x' : W3), (∀ k, Function.update σ i g k = c → side k x = side k x') →
      ∀ k, σ k = c → k ≠ i → side k x = side k x' := by
    intro c x x' hx k hk hki
    exact hx k (by rw [update_eq_of_ne σ i k g hki]; exact hk)
  cases hσ : σ i
  · -- the number i was with the first carrier
    have hGx : ∀ x y b, G (setSide i x b) y = G x y := fun x y b =>
      hG _ y x y (setSide_off σ true i (by rw [hσ]; decide) x b) rfl
    have hNe : ∀ x y, (onWay i (Matrix.of fun a b => u a * v b) * N) x y =
        u (side i x) * (∑ b, v b * F (setSide i x b) y) * G x y := by
      intro x y
      rw [onWay_mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hN, hGx]
      simp only [Matrix.of_apply]
      ring
    have hH : ∀ x y x' y', (∀ k, σ k = false → k ≠ i → side k x = side k x') → y.1 = y'.1 →
        (∑ b, v b * F (setSide i x b) y) = ∑ b, v b * F (setSide i x' b) y' := by
      intro x y x' y' hx hy
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hF _ y _ y' (setSide_agree σ false i x x' b hx) hy]
    cases g
    · refine ⟨fun x y => u (side i x) * ∑ b, v b * F (setSide i x b) y, G, ?_, ?_, ?_⟩
      · intro x y; rw [hNe]
      · intro x y x' y' hx hy
        show u (side i x) * ∑ b, v b * F (setSide i x b) y = u (side i x') * ∑ b, v b * F (setSide i x' b) y'
        rw [hx i hgi, hH x y x' y' (back false x x' hx) hy]
      · intro x y x' y' hx hy
        refine hG x y x' y' (fun k hk => hx k ?_) hy
        have hki : k ≠ i := by rintro rfl; rw [hσ] at hk; exact Bool.false_ne_true hk
        rw [update_eq_of_ne σ i k false hki]; exact hk
    · refine ⟨fun x y => ∑ b, v b * F (setSide i x b) y, fun x y => u (side i x) * G x y, ?_, ?_, ?_⟩
      · intro x y; rw [hNe]; ring
      · intro x y x' y' hx hy
        exact hH x y x' y' (back false x x' hx) hy
      · intro x y x' y' hx hy
        show u (side i x) * G x y = u (side i x') * G x' y'
        rw [hx i hgi]
        congr 1
        refine hG x y x' y' (fun k hk => hx k ?_) hy
        have hki : k ≠ i := by rintro rfl; rw [hσ] at hk; exact Bool.false_ne_true hk
        rw [update_eq_of_ne σ i k true hki]; exact hk
  · -- the number i was with the second carrier
    have hFx : ∀ x y b, F (setSide i x b) y = F x y := fun x y b =>
      hF _ y x y (setSide_off σ false i (by rw [hσ]; decide) x b) rfl
    have hNe : ∀ x y, (onWay i (Matrix.of fun a b => u a * v b) * N) x y =
        u (side i x) * F x y * (∑ b, v b * G (setSide i x b) y) := by
      intro x y
      rw [onWay_mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hN, hFx]
      simp only [Matrix.of_apply]
      ring
    have hH : ∀ x y x' y', (∀ k, σ k = true → k ≠ i → side k x = side k x') → y.2 = y'.2 →
        (∑ b, v b * G (setSide i x b) y) = ∑ b, v b * G (setSide i x' b) y' := by
      intro x y x' y' hx hy
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hG _ y _ y' (setSide_agree σ true i x x' b hx) hy]
    cases g
    · refine ⟨fun x y => u (side i x) * F x y, fun x y => ∑ b, v b * G (setSide i x b) y, ?_, ?_, ?_⟩
      · intro x y; rw [hNe]
      · intro x y x' y' hx hy
        show u (side i x) * F x y = u (side i x') * F x' y'
        rw [hx i hgi]
        congr 1
        refine hF x y x' y' (fun k hk => hx k ?_) hy
        have hki : k ≠ i := by rintro rfl; rw [hσ] at hk; exact absurd hk (by decide)
        rw [update_eq_of_ne σ i k false hki]; exact hk
      · intro x y x' y' hx hy
        exact hH x y x' y' (back true x x' hx) hy
    · refine ⟨F, fun x y => u (side i x) * ∑ b, v b * G (setSide i x b) y, ?_, ?_, ?_⟩
      · intro x y; rw [hNe]; ring
      · intro x y x' y' hx hy
        refine hF x y x' y' (fun k hk => hx k ?_) hy
        have hki : k ≠ i := by rintro rfl; rw [hσ] at hk; exact absurd hk (by decide)
        rw [update_eq_of_ne σ i k true hki]; exact hk
      · intro x y x' y' hx hy
        show u (side i x) * ∑ b, v b * G (setSide i x b) y = u (side i x') * ∑ b, v b * G (setSide i x' b) y'
        rw [hx i hgi, hH x y x' y' (back true x x' hx) hy]

section Trees

variable {A : APFSib.WorldInst.Sit → Type} {sem : ∀ s, A s → APFSib.Fragment.Inst APFSib.WorldInst.Sit}

theorem sideOf_update_same (P0 : ZMod 2) (s : Fin 3 → APFSib.WorldInst.Sit) (i : Fin 3) (nx : APFSib.WorldInst.Sit)
    (h : par nx.2.2 = par (s i).2.2) : sideOf P0 (Function.update s i nx) = sideOf P0 s := by
  funext k
  by_cases hki : k = i
  · subst hki
    simp only [sideOf, Function.update_self, h]
  · simp only [sideOf, Function.update_of_ne hki]

theorem sideOf_update (P0 : ZMod 2) (s : Fin 3 → APFSib.WorldInst.Sit) (i : Fin 3) (nx : APFSib.WorldInst.Sit) :
    sideOf P0 (Function.update s i nx) = Function.update (sideOf P0 s) i (sideOf P0 (Function.update s i nx) i) := by
  funext k
  by_cases hki : k = i
  · subst hki
    rw [Function.update_self]
  · rw [Function.update_of_ne hki]
    simp only [sideOf, Function.update_of_ne hki]

theorem split_step
    (hk : ∀ s a, KeepsParity ⟨(sem s a).n, (sem s a).K, (sem s a).next⟩ s) (P0 : ZMod 2)
    (s : Fin 3 → APFSib.WorldInst.Sit) (b : JAct A s)
    (hb : Sum.elim (fun _ => True) (fun p => (s p.1.1).2.2 = (s p.1.2).2.2) b)
    (N : Matrix W3 (Fin 2 × Fin 2) ℂ) (h : SplitBy (sideOf P0 s) N) (j : Fin (jsem sem s b).n) :
    SplitBy (sideOf P0 ((jsem sem s b).next j)) ((jsem sem s b).K j * N) := by
  cases b with
  | inl a =>
    obtain ⟨i, a⟩ := a
    show SplitBy (sideOf P0 (Function.update s i ((sem (s i) a).next j))) (onWay i ((sem (s i) a).K j) * N)
    rcases hk (s i) a j with hp | ⟨u, v, huv⟩
    · rw [sideOf_update_same P0 s i _ hp]
      exact split_onWay _ _ _ _ h
    · rw [sideOf_update P0 s i]
      have huv' : (sem (s i) a).K j = Matrix.of fun a b => u a * v b := huv
      rw [huv']
      exact split_rank_one _ _ _ _ _ _ h
  | inr p =>
    show SplitBy (sideOf P0 s) (meetK p.1.1 p.1.2 _ * N)
    have hb' : (s p.1.1).2.2 = (s p.1.2).2.2 := hb
    refine split_meet _ _ _ _ _ ?_ h
    simp only [sideOf, hb']

theorem split_leaves
    (hk : ∀ s a, KeepsParity ⟨(sem s a).n, (sem s a).K, (sem s a).next⟩ s) (P0 : ZMod 2) :
    ∀ {s : Fin 3 → APFSib.WorldInst.Sit} (t : Tree8 (JAct A) (jsem sem) s), MeetsAtOnePlace t →
      ∀ N : Matrix W3 (Fin 2 × Fin 2) ℂ, SplitBy (sideOf P0 s) N →
        ∀ l, ∃ σ, SplitBy σ (leafK8 t l * N) := by
  intro s t
  induction t with
  | done s =>
    intro _ N hN l
    exact ⟨_, by simpa [leafK8] using hN⟩
  | step s b child ih =>
    intro ht N hN l
    obtain ⟨hb, hc⟩ := ht
    have hl : leafK8 (Tree8.step s b child) l =
        leafK8 (child ((finSigmaFinEquiv (n := fun j => leafN8 (child j))).symm l).1)
          ((finSigmaFinEquiv (n := fun j => leafN8 (child j))).symm l).2 *
        (jsem sem s b).K ((finSigmaFinEquiv (n := fun j => leafN8 (child j))).symm l).1 := rfl
    rw [hl, Matrix.mul_assoc]
    exact ih _ (hc _) _ (split_step hk P0 s b hb N hN _) _

end Trees


theorem readHelper_mul_apply (hh : Fin 2) (N : Matrix W3 (Fin 2 × Fin 2) ℂ) (a b : Fin 2 × Fin 2) :
    (readHelper hh * N) a b = N ((a.1, hh), a.2) b := by
  obtain ⟨a1, a2⟩ := a
  simp only [Matrix.mul_apply, readHelper, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases hh <;> fin_cases a1 <;> fin_cases a2 <;> simp

theorem cnot_apply (a b : Fin 2 × Fin 2) :
    APFOne.Universal.cnot a b = if a.1 = b.1 ∧ (a.2 = b.2 ↔ b.1 = 0) then 1 else 0 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [APFOne.Universal.cnot, APFOne.Universal.ctrl, APFOne.Universal.P0, APFOne.Universal.P1,
      APFOne.Universal.Xm, APFTarget.kron]

theorem cnot_overlap (K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ∑ a, ∑ b, star (APFOne.Universal.cnot a b) * K a b = K (0, 0) (0, 0) + K (0, 1) (0, 1) + K (1, 1) (1, 0) + K (1, 0) (1, 1) := by
  simp only [cnot_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp
  ring

theorem cs4 (p q : Fin 4 → ℂ) :
    Complex.normSq (∑ m, p m * q m) ≤ (∑ m, Complex.normSq (p m)) * (∑ m, Complex.normSq (q m)) := by
  simp only [Complex.normSq_eq_norm_sq]
  have h1 : ‖∑ m, p m * q m‖ ≤ ∑ m, ‖p m‖ * ‖q m‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun m _ => norm_mul _ _)))
  have h2 : (∑ m, ‖p m‖ * ‖q m‖) ^ 2 ≤ (∑ m, ‖p m‖ ^ 2) * (∑ m, ‖q m‖ ^ 2) := by
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (‖p 0‖ * ‖q 1‖ - ‖p 1‖ * ‖q 0‖), sq_nonneg (‖p 0‖ * ‖q 2‖ - ‖p 2‖ * ‖q 0‖),
      sq_nonneg (‖p 0‖ * ‖q 3‖ - ‖p 3‖ * ‖q 0‖), sq_nonneg (‖p 1‖ * ‖q 2‖ - ‖p 2‖ * ‖q 1‖),
      sq_nonneg (‖p 1‖ * ‖q 3‖ - ‖p 3‖ * ‖q 1‖), sq_nonneg (‖p 2‖ * ‖q 3‖ - ‖p 3‖ * ‖q 2‖)]
  have h0 : 0 ≤ ‖∑ m, p m * q m‖ := norm_nonneg _
  calc ‖∑ m, p m * q m‖ ^ 2 ≤ (∑ m, ‖p m‖ * ‖q m‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2


theorem cs4e (p0 p1 p2 p3 q0 q1 q2 q3 : ℂ) :
    Complex.normSq (p0 * q0 + p1 * q1 + p2 * q2 + p3 * q3) ≤
      (Complex.normSq p0 + Complex.normSq p1 + Complex.normSq p2 + Complex.normSq p3) *
        (Complex.normSq q0 + Complex.normSq q1 + Complex.normSq q2 + Complex.normSq q3) := by
  have h := cs4 ![p0, p1, p2, p3] ![q0, q1, q2, q3]
  simpa [Fin.sum_univ_four] using h

theorem overlap_bound_FF (f : Fin 2 → Fin 2 → Fin 2 → ℂ) (g : Fin 2 → ℂ) :
    Complex.normSq (f 0 0 0 * g 0 + f 0 1 0 * g 1 + f 1 1 1 * g 0 + f 1 0 1 * g 1) ≤
      2 * ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2, Complex.normSq (f a.1 a.2 b.1 * g b.2) := by
  have cs := cs4e (f 0 0 0) (f 0 1 0) (f 1 1 1) (f 1 0 1) (g 0) (g 1) (g 0) (g 1)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_mul]
  refine cs.trans ?_
  nlinarith [mul_nonneg (Complex.normSq_nonneg (f 0 0 0)) (Complex.normSq_nonneg (g 0)), mul_nonneg (Complex.normSq_nonneg (f 0 0 0)) (Complex.normSq_nonneg (g 1)), mul_nonneg (Complex.normSq_nonneg (f 0 0 1)) (Complex.normSq_nonneg (g 0)), mul_nonneg (Complex.normSq_nonneg (f 0 0 1)) (Complex.normSq_nonneg (g 1)), mul_nonneg (Complex.normSq_nonneg (f 0 1 0)) (Complex.normSq_nonneg (g 0)), mul_nonneg (Complex.normSq_nonneg (f 0 1 0)) (Complex.normSq_nonneg (g 1)), mul_nonneg (Complex.normSq_nonneg (f 0 1 1)) (Complex.normSq_nonneg (g 0)), mul_nonneg (Complex.normSq_nonneg (f 0 1 1)) (Complex.normSq_nonneg (g 1)), mul_nonneg (Complex.normSq_nonneg (f 1 0 0)) (Complex.normSq_nonneg (g 0)), mul_nonneg (Complex.normSq_nonneg (f 1 0 0)) (Complex.normSq_nonneg (g 1)), mul_nonneg (Complex.normSq_nonneg (f 1 0 1)) (Complex.normSq_nonneg (g 0)), mul_nonneg (Complex.normSq_nonneg (f 1 0 1)) (Complex.normSq_nonneg (g 1)), mul_nonneg (Complex.normSq_nonneg (f 1 1 0)) (Complex.normSq_nonneg (g 0)), mul_nonneg (Complex.normSq_nonneg (f 1 1 0)) (Complex.normSq_nonneg (g 1)), mul_nonneg (Complex.normSq_nonneg (f 1 1 1)) (Complex.normSq_nonneg (g 0)), mul_nonneg (Complex.normSq_nonneg (f 1 1 1)) (Complex.normSq_nonneg (g 1))]

theorem overlap_bound_FT (f : Fin 2 → Fin 2 → ℂ) (g : Fin 2 → Fin 2 → ℂ) :
    Complex.normSq (f 0 0 * g 0 0 + f 0 0 * g 1 1 + f 1 1 * g 1 0 + f 1 1 * g 0 1) ≤
      2 * ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2, Complex.normSq (f a.1 b.1 * g a.2 b.2) := by
  have cs := cs4e (f 0 0) (f 0 0) (f 1 1) (f 1 1) (g 0 0) (g 1 1) (g 1 0) (g 0 1)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_mul]
  refine cs.trans ?_
  nlinarith [mul_nonneg (Complex.normSq_nonneg (f 0 0)) (Complex.normSq_nonneg (g 0 0)), mul_nonneg (Complex.normSq_nonneg (f 0 0)) (Complex.normSq_nonneg (g 0 1)), mul_nonneg (Complex.normSq_nonneg (f 0 0)) (Complex.normSq_nonneg (g 1 0)), mul_nonneg (Complex.normSq_nonneg (f 0 0)) (Complex.normSq_nonneg (g 1 1)), mul_nonneg (Complex.normSq_nonneg (f 0 1)) (Complex.normSq_nonneg (g 0 0)), mul_nonneg (Complex.normSq_nonneg (f 0 1)) (Complex.normSq_nonneg (g 0 1)), mul_nonneg (Complex.normSq_nonneg (f 0 1)) (Complex.normSq_nonneg (g 1 0)), mul_nonneg (Complex.normSq_nonneg (f 0 1)) (Complex.normSq_nonneg (g 1 1)), mul_nonneg (Complex.normSq_nonneg (f 1 0)) (Complex.normSq_nonneg (g 0 0)), mul_nonneg (Complex.normSq_nonneg (f 1 0)) (Complex.normSq_nonneg (g 0 1)), mul_nonneg (Complex.normSq_nonneg (f 1 0)) (Complex.normSq_nonneg (g 1 0)), mul_nonneg (Complex.normSq_nonneg (f 1 0)) (Complex.normSq_nonneg (g 1 1)), mul_nonneg (Complex.normSq_nonneg (f 1 1)) (Complex.normSq_nonneg (g 0 0)), mul_nonneg (Complex.normSq_nonneg (f 1 1)) (Complex.normSq_nonneg (g 0 1)), mul_nonneg (Complex.normSq_nonneg (f 1 1)) (Complex.normSq_nonneg (g 1 0)), mul_nonneg (Complex.normSq_nonneg (f 1 1)) (Complex.normSq_nonneg (g 1 1))]

theorem overlap_bound_TF (f : Fin 2 → Fin 2 → ℂ) (g : Fin 2 → Fin 2 → ℂ) :
    Complex.normSq (f 0 0 * g 0 0 + f 1 0 * g 0 1 + f 1 1 * g 1 0 + f 0 1 * g 1 1) ≤
      2 * ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2, Complex.normSq (f a.2 b.1 * g a.1 b.2) := by
  have cs := cs4e (f 0 0) (f 1 0) (f 1 1) (f 0 1) (g 0 0) (g 0 1) (g 1 0) (g 1 1)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_mul]
  refine cs.trans ?_
  nlinarith [mul_nonneg (Complex.normSq_nonneg (f 0 0)) (Complex.normSq_nonneg (g 0 0)), mul_nonneg (Complex.normSq_nonneg (f 0 0)) (Complex.normSq_nonneg (g 0 1)), mul_nonneg (Complex.normSq_nonneg (f 0 0)) (Complex.normSq_nonneg (g 1 0)), mul_nonneg (Complex.normSq_nonneg (f 0 0)) (Complex.normSq_nonneg (g 1 1)), mul_nonneg (Complex.normSq_nonneg (f 0 1)) (Complex.normSq_nonneg (g 0 0)), mul_nonneg (Complex.normSq_nonneg (f 0 1)) (Complex.normSq_nonneg (g 0 1)), mul_nonneg (Complex.normSq_nonneg (f 0 1)) (Complex.normSq_nonneg (g 1 0)), mul_nonneg (Complex.normSq_nonneg (f 0 1)) (Complex.normSq_nonneg (g 1 1)), mul_nonneg (Complex.normSq_nonneg (f 1 0)) (Complex.normSq_nonneg (g 0 0)), mul_nonneg (Complex.normSq_nonneg (f 1 0)) (Complex.normSq_nonneg (g 0 1)), mul_nonneg (Complex.normSq_nonneg (f 1 0)) (Complex.normSq_nonneg (g 1 0)), mul_nonneg (Complex.normSq_nonneg (f 1 0)) (Complex.normSq_nonneg (g 1 1)), mul_nonneg (Complex.normSq_nonneg (f 1 1)) (Complex.normSq_nonneg (g 0 0)), mul_nonneg (Complex.normSq_nonneg (f 1 1)) (Complex.normSq_nonneg (g 0 1)), mul_nonneg (Complex.normSq_nonneg (f 1 1)) (Complex.normSq_nonneg (g 1 0)), mul_nonneg (Complex.normSq_nonneg (f 1 1)) (Complex.normSq_nonneg (g 1 1))]

theorem overlap_bound_TT (f : Fin 2 → ℂ) (g : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Complex.normSq (f 0 * g 0 0 0 + f 0 * g 0 1 1 + f 1 * g 1 1 0 + f 1 * g 1 0 1) ≤
      2 * ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2, Complex.normSq (f b.1 * g a.1 a.2 b.2) := by
  have cs := cs4e (f 0) (f 0) (f 1) (f 1) (g 0 0 0) (g 0 1 1) (g 1 1 0) (g 1 0 1)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_mul]
  refine cs.trans ?_
  nlinarith [mul_nonneg (Complex.normSq_nonneg (f 0)) (Complex.normSq_nonneg (g 0 0 0)), mul_nonneg (Complex.normSq_nonneg (f 0)) (Complex.normSq_nonneg (g 0 0 1)), mul_nonneg (Complex.normSq_nonneg (f 0)) (Complex.normSq_nonneg (g 0 1 0)), mul_nonneg (Complex.normSq_nonneg (f 0)) (Complex.normSq_nonneg (g 0 1 1)), mul_nonneg (Complex.normSq_nonneg (f 0)) (Complex.normSq_nonneg (g 1 0 0)), mul_nonneg (Complex.normSq_nonneg (f 0)) (Complex.normSq_nonneg (g 1 0 1)), mul_nonneg (Complex.normSq_nonneg (f 0)) (Complex.normSq_nonneg (g 1 1 0)), mul_nonneg (Complex.normSq_nonneg (f 0)) (Complex.normSq_nonneg (g 1 1 1)), mul_nonneg (Complex.normSq_nonneg (f 1)) (Complex.normSq_nonneg (g 0 0 0)), mul_nonneg (Complex.normSq_nonneg (f 1)) (Complex.normSq_nonneg (g 0 0 1)), mul_nonneg (Complex.normSq_nonneg (f 1)) (Complex.normSq_nonneg (g 0 1 0)), mul_nonneg (Complex.normSq_nonneg (f 1)) (Complex.normSq_nonneg (g 0 1 1)), mul_nonneg (Complex.normSq_nonneg (f 1)) (Complex.normSq_nonneg (g 1 0 0)), mul_nonneg (Complex.normSq_nonneg (f 1)) (Complex.normSq_nonneg (g 1 0 1)), mul_nonneg (Complex.normSq_nonneg (f 1)) (Complex.normSq_nonneg (g 1 1 0)), mul_nonneg (Complex.normSq_nonneg (f 1)) (Complex.normSq_nonneg (g 1 1 1))]


theorem side_cases (σ : Fin 3 → Bool) (c : Bool) (x x' : W3) (h0 : σ 0 = c → side 0 x = side 0 x')
    (h1 : σ 1 = c → side 1 x = side 1 x') (h2 : σ 2 = c → side 2 x = side 2 x') :
    ∀ i, σ i = c → side i x = side i x' := by
  intro i
  fin_cases i
  exacts [h0, h1, h2]

theorem wit_bound (σ : Fin 3 → Bool) (N : Matrix W3 (Fin 2 × Fin 2) ℂ) (h : SplitBy σ N) (hh : Fin 2) :
    Complex.normSq (∑ a, ∑ b, star (APFOne.Universal.cnot a b) * (readHelper hh * N) a b) ≤
      2 * ∑ a, ∑ b, Complex.normSq ((readHelper hh * N) a b) := by
  obtain ⟨F, G, hN, hF, hG⟩ := h
  have hK : ∀ a b, (readHelper hh * N) a b = F ((a.1, hh), a.2) b * G ((a.1, hh), a.2) b := by
    intro a b
    rw [readHelper_mul_apply, hN]
  rw [cnot_overlap]
  cases h0 : σ 0 <;> cases h2 : σ 2
  · have hM : readHelper hh * N = Matrix.of fun a b =>
        (fun c' t' c => F ((c', hh), t') (c, 0)) a.1 a.2 b.1 * (fun t => G ((0, hh), 0) (0, t)) b.2 := by
      ext a b
      rw [hK, Matrix.of_apply]
      congr 1
      · exact hF _ _ _ _ (fun i _ => rfl) rfl
      · exact hG _ _ _ _ (side_cases σ true _ _ (fun e => absurd (h0.symm.trans e) (by decide))
          (fun _ => rfl) (fun e => absurd (h2.symm.trans e) (by decide))) rfl
    rw [hM]
    simp only [Matrix.of_apply]
    exact overlap_bound_FF (fun c' t' c => F ((c', hh), t') (c, 0)) (fun t => G ((0, hh), 0) (0, t))
  · have hM : readHelper hh * N = Matrix.of fun a b =>
        (fun c' c => F ((c', hh), 0) (c, 0)) a.1 b.1 * (fun t' t => G ((0, hh), t') (0, t)) a.2 b.2 := by
      ext a b
      rw [hK, Matrix.of_apply]
      congr 1
      · exact hF _ _ _ _ (side_cases σ false _ _ (fun _ => rfl) (fun _ => rfl)
          (fun e => absurd (h2.symm.trans e) (by decide))) rfl
      · exact hG _ _ _ _ (side_cases σ true _ _ (fun e => absurd (h0.symm.trans e) (by decide))
          (fun _ => rfl) (fun _ => rfl)) rfl
    rw [hM]
    simp only [Matrix.of_apply]
    exact overlap_bound_FT (fun c' c => F ((c', hh), 0) (c, 0)) (fun t' t => G ((0, hh), t') (0, t))
  · have hM : readHelper hh * N = Matrix.of fun a b =>
        (fun t' c => F ((0, hh), t') (c, 0)) a.2 b.1 * (fun c' t => G ((c', hh), 0) (0, t)) a.1 b.2 := by
      ext a b
      rw [hK, Matrix.of_apply]
      congr 1
      · exact hF _ _ _ _ (side_cases σ false _ _ (fun e => absurd (h0.symm.trans e) (by decide))
          (fun _ => rfl) (fun _ => rfl)) rfl
      · exact hG _ _ _ _ (side_cases σ true _ _ (fun _ => rfl) (fun _ => rfl)
          (fun e => absurd (h2.symm.trans e) (by decide))) rfl
    rw [hM]
    simp only [Matrix.of_apply]
    exact overlap_bound_TF (fun t' c => F ((0, hh), t') (c, 0)) (fun c' t => G ((c', hh), 0) (0, t))
  · have hM : readHelper hh * N = Matrix.of fun a b =>
        (fun c => F ((0, hh), 0) (c, 0)) b.1 * (fun c' t' t => G ((c', hh), t') (0, t)) a.1 a.2 b.2 := by
      ext a b
      rw [hK, Matrix.of_apply]
      congr 1
      · exact hF _ _ _ _ (side_cases σ false _ _ (fun e => absurd (h0.symm.trans e) (by decide))
          (fun _ => rfl) (fun e => absurd (h2.symm.trans e) (by decide))) rfl
      · exact hG _ _ _ _ (fun i _ => rfl) rfl
    rw [hM]
    simp only [Matrix.of_apply]
    exact overlap_bound_TT (fun c => F ((0, hh), 0) (c, 0)) (fun c' t' t => G ((c', hh), t') (0, t))

theorem unit_sandwich (K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (j l i k : Fin 2 × Fin 2) :
    (K * unitM j l * Kᴴ) i k = K i j * star (K k l) := by
  simp [Matrix.mul_apply, unitM, Matrix.conjTranspose_apply, ite_and, Finset.sum_ite_eq']

theorem star_cnot (a b : Fin 2 × Fin 2) : star (APFOne.Universal.cnot a b) = APFOne.Universal.cnot a b := by
  rw [cnot_apply]
  split_ifs <;> simp

theorem wit_one (K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    cnotWit (fun ρ => K * ρ * Kᴴ) =
      ((Complex.normSq (∑ a, ∑ b, star (APFOne.Universal.cnot a b) * K a b) : ℝ) : ℂ) := by
  unfold cnotWit
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  beta_reduce
  rw [unit_sandwich, map_mul]
  have hs : (starRingEnd ℂ) (star (APFOne.Universal.cnot k l)) = APFOne.Universal.cnot k l := by
    rw [Complex.star_def, Complex.conj_conj]
  rw [show (starRingEnd ℂ) (star (APFOne.Universal.cnot k l)) = APFOne.Universal.cnot k l from hs]
  simp only [Complex.star_def]
  ring

theorem wit_add (Φ Ψ : APFOne.Universal.M4 → APFOne.Universal.M4) :
    cnotWit (fun ρ => Φ ρ + Ψ ρ) = cnotWit Φ + cnotWit Ψ := by
  unfold cnotWit
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem wit_sum {n : ℕ} (Φ : Fin n → APFOne.Universal.M4 → APFOne.Universal.M4) :
    cnotWit (fun ρ => ∑ q, Φ q ρ) = ∑ q, cnotWit (Φ q) := by
  unfold cnotWit
  simp only [Matrix.sum_apply, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]


theorem wit_kraus {n : ℕ} (K : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    cnotWit (fun ρ => ∑ q, K q * ρ * (K q)ᴴ) =
      ∑ q, ((Complex.normSq (∑ a, ∑ b, star (APFOne.Universal.cnot a b) * K q a b) : ℝ) : ℂ) := by
  rw [wit_sum (fun q ρ => K q * ρ * (K q)ᴴ)]
  exact Finset.sum_congr rfl (fun q _ => wit_one (K q))

theorem wit_cnot : cnotWit (fun ρ => APFOne.Universal.cnot * ρ * (APFOne.Universal.cnot)ᴴ) = 16 := by
  rw [wit_one, cnot_overlap]
  simp only [cnot_apply]
  norm_num [Complex.normSq_apply]

theorem kraus_sq_sum {n : ℕ} (K : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (h : ∑ q, (K q)ᴴ * K q = 1) : ∑ q, ∑ a, ∑ b, Complex.normSq (K q a b) = 4 := by
  have hb : ∀ b, ((∑ q, ∑ a, Complex.normSq (K q a b) : ℝ) : ℂ) = 1 := by
    intro b
    have e := congrFun (congrFun h b) b
    rw [Matrix.sum_apply, Matrix.one_apply_eq] at e
    rw [← e]
    push_cast
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.conjTranspose_apply, ← Complex.mul_conj, mul_comm, Complex.star_def]
  have hb' : ∀ b, ∑ q, ∑ a, Complex.normSq (K q a b) = 1 := fun b => by exact_mod_cast hb b
  calc ∑ q, ∑ a, ∑ b, Complex.normSq (K q a b) = ∑ q, ∑ b, ∑ a, Complex.normSq (K q a b) :=
        Finset.sum_congr rfl (fun q _ => Finset.sum_comm)
    _ = ∑ b, ∑ q, ∑ a, Complex.normSq (K q a b) := Finset.sum_comm
    _ = 4 := by simp only [hb', Finset.sum_const, Finset.card_univ]; simp

theorem split_helperIn (s0 : Fin 3 → Sit) (hpar : par (s0 2).2.2 ≠ par (s0 0).2.2) :
    SplitBy (sideOf (par (s0 0).2.2) s0) helperIn := by
  have h0 : sideOf (par (s0 0).2.2) s0 0 = false := by simp [sideOf]
  have h2 : sideOf (par (s0 0).2.2) s0 2 = true := by simp [sideOf, hpar]
  refine ⟨fun x y => if x.1.1 = y.1 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0,
    fun x y => if x.2 = y.2 then 1 else 0, ?_, ?_, ?_⟩
  · intro x y
    simp only [helperIn, Matrix.of_apply]
    split_ifs <;> simp_all
  · intro x y x' y' hx hy
    have e : side 0 x = side 0 x' := hx 0 h0
    simp only [side] at e
    simp only [show x.1.1 = x'.1.1 from e, hy]
  · intro x y x' y' hx hy
    have e : side 2 x = side 2 x' := hx 2 h2
    simp only [side] at e
    simp only [show x.2 = x'.2 from e, hy]

theorem world_keeps (sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = APFSib.WorldJoin.worldGadget s)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = APFSib.WorldJoin.worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = APFOne.QuarterRaw.quarterRaw s)
    (h3 : ∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) :
    ∀ s a, KeepsParity ⟨(sem s a).n, (sem s a).K, (sem s a).next⟩ s := by
  intro s a
  fin_cases a
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, h0]; exact worldGadget_keeps s
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, h1]; exact worldXread_keeps s
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, h2]; exact quarterRaw_keeps s
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, h3]; exact worldWeak_keeps s

theorem across_parity_the_witness_is_at_most_eight {A : Sit → Type} (sem : ∀ s, A s → APFSib.Fragment.Inst Sit)
    (hk : ∀ s a, KeepsParity ⟨(sem s a).n, (sem s a).K, (sem s a).next⟩ s)
    (s0 : Fin 3 → Sit) (hpar : par (s0 2).2.2 ≠ par (s0 0).2.2)
    (t : Tree8 (JAct A) (jsem sem) s0) (ht : MeetsAtOnePlace t) :
    (cnotWit (carrierChan t)).re ≤ 8 := by
  have hw : cnotWit (carrierChan t) =
      ∑ q, ((Complex.normSq (∑ a, ∑ b, star (APFOne.Universal.cnot a b) * carrierK t q a b) : ℝ) : ℂ) :=
    wit_kraus (carrierK t)
  rw [hw, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hsum := kraus_sq_sum (carrierK t)
    (APFSib.MeetWorldThm.every_process_tree_of_the_world_of_two_pairs_with_meetings_gives_the_two_carriers_maps_summing_to_one sem s0 t)
  have hb : ∀ q, Complex.normSq (∑ a, ∑ b, star (APFOne.Universal.cnot a b) * carrierK t q a b) ≤
      2 * ∑ a, ∑ b, Complex.normSq (carrierK t q a b) := by
    intro q
    obtain ⟨σ, hσ⟩ := split_leaves hk (par (s0 0).2.2) t ht helperIn (split_helperIn s0 hpar)
      (finProdFinEquiv.symm q).1
    have hc : carrierK t q = readHelper (finProdFinEquiv.symm q).2 *
        (leafK8 t (finProdFinEquiv.symm q).1 * helperIn) := by
      unfold carrierK
      rw [Matrix.mul_assoc]
    rw [hc]
    exact wit_bound σ _ hσ _
  calc ∑ q, Complex.normSq (∑ a, ∑ b, star (APFOne.Universal.cnot a b) * carrierK t q a b)
      ≤ ∑ q, 2 * ∑ a, ∑ b, Complex.normSq (carrierK t q a b) := Finset.sum_le_sum (fun q _ => hb q)
    _ = 8 := by rw [← Finset.mul_sum, hsum]; norm_num

theorem cnot_term_re (a b c d : Fin 2 × Fin 2) (D : ℂ) (ε : ℝ) (hD : |D.re| < ε) :
    -ε * (APFOne.Universal.cnot a b * APFOne.Universal.cnot c d).re ≤
      (star (APFOne.Universal.cnot a b) * APFOne.Universal.cnot c d * D).re := by
  rw [star_cnot, cnot_apply a b, cnot_apply c d]
  have hl : -ε ≤ D.re := by linarith [neg_abs_le D.re]
  split_ifs <;> simp [hl]

theorem cnot_sum_sq : ∑ i, ∑ j, ∑ k, ∑ l, (APFOne.Universal.cnot i j * APFOne.Universal.cnot k l).re = 16 := by
  simp only [cnot_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem wit_re_of_near (Φ : APFOne.Universal.M4 → APFOne.Universal.M4) (ε : ℝ)
    (h : ∀ j l, APFTarget.Near ε (Φ (unitM j l))
      (APFOne.Universal.cnot * unitM j l * (APFOne.Universal.cnot)ᴴ)) :
    16 - 16 * ε ≤ (cnotWit Φ).re := by
  have hd : cnotWit Φ = cnotWit (fun ρ => APFOne.Universal.cnot * ρ * (APFOne.Universal.cnot)ᴴ) +
      ∑ i, ∑ j, ∑ k, ∑ l, star (APFOne.Universal.cnot i j) * APFOne.Universal.cnot k l *
        (Φ (unitM j l) i k - (APFOne.Universal.cnot * unitM j l * (APFOne.Universal.cnot)ᴴ) i k) := by
    unfold cnotWit
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hd, wit_cnot, Complex.add_re]
  simp only [Complex.re_sum]
  have hlow : ∑ i, ∑ j, ∑ k, ∑ l, -ε * (APFOne.Universal.cnot i j * APFOne.Universal.cnot k l).re ≤
      ∑ i, ∑ j, ∑ k, ∑ l, (star (APFOne.Universal.cnot i j) * APFOne.Universal.cnot k l *
        (Φ (unitM j l) i k - (APFOne.Universal.cnot * unitM j l * (APFOne.Universal.cnot)ᴴ) i k)).re :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ =>
      Finset.sum_le_sum (fun l _ => cnot_term_re i j k l _ ε ((h j l) i k).1))))
  simp only [← Finset.mul_sum, cnot_sum_sq] at hlow
  norm_num at hlow ⊢
  linarith

theorem across_parity_no_tree_comes_nearer_than_a_half_to_CNOT {A : Sit → Type}
    (sem : ∀ s, A s → APFSib.Fragment.Inst Sit)
    (hk : ∀ s a, KeepsParity ⟨(sem s a).n, (sem s a).K, (sem s a).next⟩ s)
    (s0 : Fin 3 → Sit) (hpar : par (s0 2).2.2 ≠ par (s0 0).2.2)
    (t : Tree8 (JAct A) (jsem sem) s0) (ht : MeetsAtOnePlace t) (ε : ℝ)
    (h : ∀ j l, APFTarget.Near ε (carrierChan t (unitM j l))
      (APFOne.Universal.cnot * unitM j l * (APFOne.Universal.cnot)ᴴ)) :
    1 / 2 ≤ ε := by
  have h1 := wit_re_of_near (carrierChan t) ε h
  have h2 := across_parity_the_witness_is_at_most_eight sem hk s0 hpar t ht
  linarith

theorem the_one_world_keeps_the_parity_of_a_kept_number_and_across_parity_its_pairs_never_come_near_CNOT :
    ∃ sem : (s : Sit) → Fin 4 → APFSib.Fragment.Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = APFSib.WorldJoin.worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = APFSib.WorldJoin.worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = APFOne.QuarterRaw.quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) ∧
      (∀ s a, KeepsParity ⟨(sem s a).n, (sem s a).K, (sem s a).next⟩ s) ∧
      cnotWit (fun ρ => APFOne.Universal.cnot * ρ * (APFOne.Universal.cnot)ᴴ) = 16 ∧
      ∀ s0 : Fin 3 → Sit, par (s0 2).2.2 ≠ par (s0 0).2.2 →
        ∀ t : Tree8 (JAct (fun _ => Fin 4)) (jsem sem) s0, MeetsAtOnePlace t →
          (cnotWit (carrierChan t)).re ≤ 8 ∧
          ∀ ε : ℝ, (∀ j l, APFTarget.Near ε (carrierChan t (unitM j l))
            (APFOne.Universal.cnot * unitM j l * (APFOne.Universal.cnot)ᴴ)) → 1 / 2 ≤ ε := by
  obtain ⟨sem, h0, h1, h2, h3, -⟩ := APFOne.TreeMixThm.the_one_world_meets_the_far_end_as_ruled
  have hk := world_keeps sem h0 h1 h2 h3
  refine ⟨sem, h0, h1, h2, h3, hk, wit_cnot, fun s0 hpar t ht => ⟨?_, fun ε h => ?_⟩⟩
  · exact across_parity_the_witness_is_at_most_eight sem hk s0 hpar t ht
  · exact across_parity_no_tree_comes_nearer_than_a_half_to_CNOT sem hk s0 hpar t ht ε h

end APFOne.ParityThm
