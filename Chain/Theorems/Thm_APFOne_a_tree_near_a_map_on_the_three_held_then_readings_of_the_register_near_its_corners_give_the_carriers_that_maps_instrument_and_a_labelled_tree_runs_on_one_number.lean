/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 328, 2026-12-01; not gated, not reviewed)
name: APFOne_a_tree_near_a_map_on_the_three_held_then_readings_of_the_register_near_its_corners_give_the_carriers_that_maps_instrument_and_a_labelled_tree_runs_on_one_number
title: A tree near a map on the three held, then readings of the register near its corners, give the carriers that
 map's instrument; and a labelled tree of one number runs on that number of the four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 10:17 Pacific: "proceed". This seat's MSG_344 (10:12): "Item 6's
 second half, given row 236's hypothesis: the register, read after a tree near the steered turn, leaves effects
 near the diagonal pair." Sib's NOTE of 2026-11-30 21:11, section 3: "A two-outcome instrument with any diagonal
 pair. Read r." Row 232 (pass 324: kronS, readOutS, resInS, chanS, wtF, split3, kronS_mul) and row 233 (pass 325:
 onWay4_two_split). Sib's labelled trees (APFSib.LabelTree and APFSib.LabelTreeThm: fullEff, graftL,
 fullEff_graft, onWay4_sum, onWay4_ct, onWay4_mul, onWay4_nought), her one-number labelled trees (APFSib.Measure:
 LTree, yesAt), and her leaves_sum_oneM, kron_mulG, helpersIn_iso and onWay4_id.
status: PROVED, for all instruments and every rule of meeting. It asks nothing of any world.
statement: in words. The three held are the two carriers and the register (helper 2); helper 3 is the helper.
 1. (conj_single, dual_entry, sum_norm_single, dual_near) If maps A_q carry every ρ to Σ A_q ρ A_qᴴ, at most
    e Σ|ρ| from c Q ρ Qᴴ entry by entry, then for every B the sum Σ A_qᴴ B A_q is at most e Σ|B| from c Qᴴ B Q:
    each entry is B read against the channel of a matrix unit.
 2. (sandwich_bound) An entry of Pᴴ M P is at most the sums of the sizes of P's two columns times a bound on M.
 3. (re_conj_mul, cs_bound) Where Σ Kᴴ K = 1 and each N_l has entries at most η, an entry of
    hᴴ (Σ K_lᴴ N_l K_l) h is at most η times the number of rows times the mean of the two diagonal entries of hᴴ h.
 4. (kron_add_right, kronS_add_left, kron_F_one_split, kronF_onWay2, readOutS_sum, helpersIn_split) F on the
    carriers beside 1 on the helpers, times G on the register, is F beside G on the three held, beside 1 on
    helper 3; the three held read at helper 3's corners, summed, is B beside 1; and the helpers' start is helper 3
    at one on each side beside the register at a half on each side.
 5. (wtF_one, sum_norm_Pm, sum_norm_kron_single, entry_le_sum, kronS_entry_bound) The counts these use.
 6. (the_instrument_through_trees) Let a tree t be near Q on the three held, ε wtF w Σ|ρ| from every start w of
    helper 3, with complete instruments; and let G, at every situation, have G o at most η from the corner o's
    projector on the register, entry by entry. Then for every F on the carriers, the sum over t's leaves of
    Kᴴ ((F beside 1) times G o on the register, read where the leaf ends) K, between the helpers' start, is at
    most (2ε + 16η) Σ|F| from twice Pᴴ Qᴴ (F beside the corner projector) Q P, P the register at a half on each
    side.
 7. (kron_one_one, sum_norm_one, the_effects_through_trees) So where labelled trees f, set at t's ends, have full
    effects G on the register, the full effect of the graft at a label, between the helpers' start, is at most
    (2ε + 16η) 4 from that with F = 1.
 8. (lift_labelled) A labelled tree of one number's instruments runs on number i of the four, with full effect at
    each label that number's effect there.
note: It is item 6's second half in the form for all instruments: what the carriers see on each answer, read
 through a tree near a map and readings of the register that are near its corners only. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_four_CZs_of_the_register_with_the_carriers_and_turns_of_the_register_between_give_any_steered_turn_and_reading_the_register_gives_any_diagonal_pair
import Theorems.Thm_APFSib_a_labelled_trees_effect_on_the_joint_is_its_full_effect_between_the_helpers_start_a_graft_sums_the_follow_ons_over_the_first_trees_leaves_and_a_yes_no_tree_runs_on_one_number

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.ResWorld APFOne.Split APFSib.Fragment APFSib.LabelTree

namespace APFOne.InstrThm
open APFSib.ResWorldThm APFOne.SplitThm APFSib.LabelTreeThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

section Generic

variable {X : Type} [Fintype X] [DecidableEq X]

theorem conj_single (A : Matrix X X ℂ) (x x' j i : X) :
    (A * Matrix.single x' x (1 : ℂ) * Aᴴ) j i = A j x' * star (A i x) := by
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  simp [ite_and, Finset.sum_ite_eq]

theorem dual_entry (A B : Matrix X X ℂ) (x x' : X) :
    (Aᴴ * B * A) x x' = ∑ i, ∑ j, B i j * (A * Matrix.single x' x (1 : ℂ) * Aᴴ) j i := by
  simp_rw [conj_single]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem sum_norm_single (x x' : X) : ∑ a, ∑ b, ‖(Matrix.single x' x (1 : ℂ)) a b‖ = 1 := by
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq, apply_ite]

theorem dual_near {ι : Type} [Fintype ι] (A : ι → Matrix X X ℂ) (Q : Matrix X X ℂ) (c e : ℝ)
    (h : ∀ (ρ : Matrix X X ℂ) (i i' : X),
      ‖(∑ q, A q * ρ * (A q)ᴴ - ((c : ℝ) : ℂ) • (Q * ρ * Qᴴ) : Matrix X X ℂ) i i'‖ ≤ e * ∑ a, ∑ b, ‖ρ a b‖)
    (B : Matrix X X ℂ) (x x' : X) :
    ‖(∑ q, (A q)ᴴ * B * A q - ((c : ℝ) : ℂ) • (Qᴴ * B * Q) : Matrix X X ℂ) x x'‖ ≤ e * ∑ i, ∑ j, ‖B i j‖ := by
  have key : (∑ q, (A q)ᴴ * B * A q - ((c : ℝ) : ℂ) • (Qᴴ * B * Q) : Matrix X X ℂ) x x' =
      ∑ i, ∑ j, B i j * (∑ q, A q * Matrix.single x' x (1 : ℂ) * (A q)ᴴ -
        ((c : ℝ) : ℂ) • (Q * Matrix.single x' x (1 : ℂ) * Qᴴ) : Matrix X X ℂ) j i := by
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dual_entry, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
  rw [key]
  calc ‖∑ i, ∑ j, B i j * (∑ q, A q * Matrix.single x' x (1 : ℂ) * (A q)ᴴ -
        ((c : ℝ) : ℂ) • (Q * Matrix.single x' x (1 : ℂ) * Qᴴ) : Matrix X X ℂ) j i‖
      ≤ ∑ i, ∑ j, ‖B i j‖ * (e * 1) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hh := h (Matrix.single x' x 1) j i
        rwa [sum_norm_single] at hh
    _ = e * ∑ i, ∑ j, ‖B i j‖ := by
        simp only [mul_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [DecidableEq X] in
theorem sandwich_bound {C : Type} [Fintype C] (P : Matrix X C ℂ) (M : Matrix X X ℂ) (b : ℝ)
    (hM : ∀ x x', ‖M x x'‖ ≤ b) (c c' : C) :
    ‖(Pᴴ * M * P) c c'‖ ≤ (∑ x, ‖P x c‖) * (∑ x, ‖P x c'‖) * b := by
  have e : (Pᴴ * M * P) c c' = ∑ x, ∑ x', star (P x c) * M x x' * P x' c' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e]
  calc ‖∑ x, ∑ x', star (P x c) * M x x' * P x' c'‖ ≤ ∑ x, ∑ x', ‖P x c‖ * b * ‖P x' c'‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' _ => ?_))
        rw [norm_mul, norm_mul, norm_star]
        gcongr
        exact hM x x'
    _ = (∑ x, ‖P x c‖) * (∑ x, ‖P x c'‖) * b := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x' _ => by ring

theorem re_conj_mul (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

theorem cs_bound {W C ι : Type} [Fintype W] [DecidableEq W] [Fintype C] [Fintype ι] (K : ι → Matrix W W ℂ)
    (hK : ∑ l, (K l)ᴴ * K l = 1) (N : ι → Matrix W W ℂ) (η : ℝ) (hη : 0 ≤ η) (hN : ∀ l p p', ‖N l p p'‖ ≤ η)
    (h : Matrix W C ℂ) (c c' : C) :
    ‖(hᴴ * (∑ l, (K l)ᴴ * N l * K l) * h) c c'‖ ≤
      η * Fintype.card W * (((hᴴ * h) c c).re + ((hᴴ * h) c' c').re) / 2 := by
  have e1 : hᴴ * (∑ l, (K l)ᴴ * N l * K l) * h = ∑ l, (K l * h)ᴴ * N l * (K l * h) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have e2 : ∀ d : C, ((hᴴ * h) d d).re = ∑ l, ∑ i, ‖(K l * h) i d‖ ^ 2 := by
    intro d
    have hh : hᴴ * h = ∑ l, (K l * h)ᴴ * (K l * h) := by
      calc hᴴ * h = hᴴ * (∑ l, (K l)ᴴ * K l) * h := by rw [hK, Matrix.mul_one]
        _ = ∑ l, (K l * h)ᴴ * (K l * h) := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    rw [hh, Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, re_conj_mul]
  rw [e1, Matrix.sum_apply, e2, e2]
  calc ‖∑ l, ((K l * h)ᴴ * N l * (K l * h)) c c'‖
      ≤ ∑ l, (∑ i, ‖(K l * h) i c‖) * (∑ i, ‖(K l * h) i c'‖) * η :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => sandwich_bound (K l * h) (N l) η (hN l) c c')
    _ ≤ ∑ l, η * Fintype.card W * (∑ i, ‖(K l * h) i c‖ ^ 2 + ∑ i, ‖(K l * h) i c'‖ ^ 2) / 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hU := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖(K l * h) i c‖) (fun _ => (1 : ℝ))
        have hV := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖(K l * h) i c'‖) (fun _ => (1 : ℝ))
        simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hU hV
        have hUV := two_mul_le_add_sq (∑ i, ‖(K l * h) i c‖) (∑ i, ‖(K l * h) i c'‖)
        have hU0 : 0 ≤ ∑ i, ‖(K l * h) i c‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have hV0 : 0 ≤ ∑ i, ‖(K l * h) i c'‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hUV hη, mul_le_mul_of_nonneg_left (add_le_add hU hV) hη]
    _ = η * Fintype.card W * (∑ l, ∑ i, ‖(K l * h) i c‖ ^ 2 + ∑ l, ∑ i, ‖(K l * h) i c'‖ ^ 2) / 2 := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]

end Generic
section Split

theorem kron_add_right {a b c d : Type} (F : Matrix a b ℂ) (G1 G2 : Matrix c d ℂ) :
    APFTarget.kron F (G1 + G2) = APFTarget.kron F G1 + APFTarget.kron F G2 := by
  ext p q
  simp [APFTarget.kron, mul_add]

theorem kronS_add_left {X Y : Type} (σ : W4 ≃ X × Y) (A1 A2 : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    kronS σ (A1 + A2) B = kronS σ A1 B + kronS σ A2 B := by
  ext p q
  simp [kronS, add_mul]

theorem kron_F_one_split (F : M4) : APFTarget.kron F (1 : M4) = kronS split3 (APFTarget.kron F (1 : M2')) 1 := by
  ext ⟨a, ⟨b, d⟩⟩ ⟨a', ⟨b', d'⟩⟩
  simp only [APFTarget.kron, kronS, split3, Equiv.coe_fn_mk, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hb : b = b' <;> by_cases hd : d = d' <;> simp [hb, hd]

theorem kronF_onWay2 (F : M4) (G : M2') :
    APFTarget.kron F (1 : M4) * onWay4 2 G = kronS split3 (APFTarget.kron F G) 1 := by
  rw [kron_F_one_split, APFOne.RegisterThm.onWay4_two_split, kronS_mul, APFSib.ResWorldThm.kron_mulG,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

theorem readOutS_sum {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    (B : Matrix X X ℂ) : ∑ y, (readOutS σ y)ᴴ * B * readOutS σ y = kronS σ B 1 := by
  ext p p'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, readOutS, kronS, Matrix.of_apply,
    Matrix.one_apply, Prod.ext_iff]
  generalize (σ p).1 = a
  generalize (σ p).2 = b
  generalize (σ p').1 = a'
  generalize (σ p').2 = b'
  simp only [apply_ite star, star_one, star_zero, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq]

theorem helpersIn_split : helpersIn = resInS split3 (fun _ => (1 : ℂ)) *
    Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c then (1 / 2 : ℂ) else 0 := by
  ext ⟨a, ⟨b, d⟩⟩ c
  simp only [helpersIn, resIn, resInS, split3, Equiv.coe_fn_mk, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ((a, b) : W8)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

end Split

section Instrument

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J}

theorem wtF_one : wtF (fun _ : Fin 2 => (1 : ℂ)) = 2 := by
  simp [wtF]

theorem sum_norm_Pm (c : Fin 2 × Fin 2) :
    ∑ x : W8, ‖(Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c then (1 / 2 : ℂ) else 0) x c‖ = 1 := by
  rcases c with ⟨c1, c2⟩
  fin_cases c1 <;> fin_cases c2 <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

theorem sum_norm_kron_single (F : M4) (o : Fin 2) :
    ∑ x : W8, ∑ x' : W8, ‖APFTarget.kron F (Matrix.single o o (1 : ℂ)) x x'‖ = ∑ a, ∑ b, ‖F a b‖ := by
  fin_cases o <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, APFTarget.kron, Matrix.single_apply]

theorem entry_le_sum (F : M4) (a b : Fin 2 × Fin 2) : ‖F a b‖ ≤ ∑ a, ∑ b, ‖F a b‖ :=
  (Finset.single_le_sum (f := fun b => ‖F a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖F a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ a))

theorem kronS_entry_bound (F : M4) (Δ : M2') (η : ℝ) (hΔ : ∀ a b, ‖Δ a b‖ ≤ η) (p p' : W4) :
    ‖kronS split3 (APFTarget.kron F Δ) 1 p p'‖ ≤ (∑ a, ∑ b, ‖F a b‖) * η := by
  simp only [kronS, APFTarget.kron, Matrix.of_apply, norm_mul, Matrix.one_apply]
  have h1 : ‖(if (split3 p).2 = (split3 p').2 then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  have hη : 0 ≤ η := (norm_nonneg _).trans (hΔ 0 0)
  calc ‖F (split3 p).1.1 (split3 p').1.1‖ * ‖Δ (split3 p).1.2 (split3 p').1.2‖ *
        ‖(if (split3 p).2 = (split3 p').2 then (1 : ℂ) else 0)‖
      ≤ (∑ a, ∑ b, ‖F a b‖) * η * 1 := by
        gcongr
        · exact entry_le_sum F _ _
        · exact hΔ _ _
    _ = (∑ a, ∑ b, ‖F a b‖) * η := mul_one _

theorem the_instrument_through_trees (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s0 : J}
    (t : TreeM Bt isem s0) (Q : Matrix W8 W8 ℂ) (ε : ℝ)
    (ht : ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ) (i i' : W8),
      ‖(chanS split3 t w ρ - ((wtF w : ℝ) : ℂ) • (Q * ρ * Qᴴ) : Matrix W8 W8 ℂ) i i'‖ ≤
        ε * wtF w * ∑ a, ∑ b, ‖ρ a b‖)
    (G : J → Fin 2 → M2') (η : ℝ) (hη : 0 ≤ η) (o : Fin 2)
    (hG : ∀ s' a b, ‖(G s' o - Matrix.single o o (1 : ℂ)) a b‖ ≤ η) (F : M4)
    (c c' : Fin 2 × Fin 2) :
    ‖(helpersInᴴ * (∑ l, (leafKM t l)ᴴ * (APFTarget.kron F 1 * onWay4 2 (G (leafEndM t l) o)) * leafKM t l) *
        helpersIn - ((2 : ℝ) : ℂ) •
        ((Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c then (1 / 2 : ℂ) else 0)ᴴ *
          (Qᴴ * APFTarget.kron F (Matrix.single o o (1 : ℂ)) * Q) *
          (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c then (1 / 2 : ℂ) else 0)) : M4) c c'‖ ≤
      (2 * ε + 16 * η) * ∑ a, ∑ b, ‖F a b‖ := by
  set Pm : Matrix W8 (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c then (1 / 2 : ℂ) else 0 with hPm
  set Zo : M2' := Matrix.single o o (1 : ℂ) with hZo
  set B : Matrix W8 W8 ℂ := APFTarget.kron F Zo with hB
  set R : Matrix W4 W8 ℂ := resInS split3 (fun _ : Fin 2 => (1 : ℂ)) with hR
  set nF : ℝ := ∑ a, ∑ b, ‖F a b‖ with hnF
  have hnF0 : 0 ≤ nF := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsplit : ∀ l, APFTarget.kron F 1 * onWay4 2 (G (leafEndM t l) o) =
      kronS split3 B 1 + kronS split3 (APFTarget.kron F (G (leafEndM t l) o - Zo)) 1 := by
    intro l
    rw [kronF_onWay2, hB, ← kronS_add_left, ← kron_add_right, add_sub_cancel]
  simp_rw [hsplit, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  rw [Matrix.mul_add, Matrix.add_mul, add_sub_right_comm, Matrix.add_apply]
  -- the main term
  set A : Fin (leafNM t) × Fin 2 → Matrix W8 W8 ℂ := fun q => readOutS split3 q.2 * leafKM t q.1 * R with hA
  have e1 : helpersInᴴ * (∑ l, (leafKM t l)ᴴ * kronS split3 B 1 * leafKM t l) * helpersIn =
      Pmᴴ * (∑ q, (A q)ᴴ * B * A q) * Pm := by
    rw [helpersIn_split, ← readOutS_sum, Fintype.sum_prod_type, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_sum, Matrix.sum_mul, hA, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rfl
  have e2 : helpersInᴴ * (∑ l, (leafKM t l)ᴴ * kronS split3 B 1 * leafKM t l) * helpersIn -
      ((2 : ℝ) : ℂ) • (Pmᴴ * (Qᴴ * B * Q) * Pm) =
      Pmᴴ * (∑ q, (A q)ᴴ * B * A q - ((2 : ℝ) : ℂ) • (Qᴴ * B * Q)) * Pm := by
    rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hdual : ∀ (ρ : Matrix W8 W8 ℂ) (i i' : W8),
      ‖(∑ q, A q * ρ * (A q)ᴴ - ((2 : ℝ) : ℂ) • (Q * ρ * Qᴴ) : Matrix W8 W8 ℂ) i i'‖ ≤
        (ε * 2) * ∑ a, ∑ b, ‖ρ a b‖ := by
    intro ρ i i'
    have h := ht (fun _ => 1) ρ i i'
    rw [wtF_one] at h
    exact h
  have hmain : ‖(helpersInᴴ * (∑ l, (leafKM t l)ᴴ * kronS split3 B 1 * leafKM t l) * helpersIn -
      ((2 : ℝ) : ℂ) • (Pmᴴ * (Qᴴ * B * Q) * Pm)) c c'‖ ≤ 2 * ε * nF := by
    rw [e2]
    have hb := sandwich_bound Pm _ ((ε * 2) * ∑ i, ∑ j, ‖B i j‖)
      (fun x x' => dual_near A Q 2 (ε * 2) hdual B x x') c c'
    rw [sum_norm_Pm, sum_norm_Pm, hB, sum_norm_kron_single] at hb
    linarith
  -- the term from the readings' misses
  have hrest : ‖(helpersInᴴ * (∑ l, (leafKM t l)ᴴ *
      kronS split3 (APFTarget.kron F (G (leafEndM t l) o - Zo)) 1 * leafKM t l) * helpersIn) c c'‖ ≤
      16 * η * nF := by
    have hb := cs_bound (fun l => leafKM t l) (leaves_sum_oneM hc t)
      (fun l => kronS split3 (APFTarget.kron F (G (leafEndM t l) o - Zo)) 1) (nF * η)
      (mul_nonneg hnF0 hη)
      (fun l p p' => kronS_entry_bound F _ η (fun a b => hG _ a b) p p') helpersIn c c'
    rw [helpersIn_iso] at hb
    have hcard : (Fintype.card W4 : ℝ) = 16 := by norm_num [W4]
    rw [hcard] at hb
    simp only [Matrix.one_apply_eq, Complex.one_re] at hb
    linarith
  calc _ ≤ ‖(helpersInᴴ * (∑ l, (leafKM t l)ᴴ * kronS split3 B 1 * leafKM t l) * helpersIn -
      ((2 : ℝ) : ℂ) • (Pmᴴ * (Qᴴ * B * Q) * Pm)) c c'‖ + ‖(helpersInᴴ * (∑ l, (leafKM t l)ᴴ *
      kronS split3 (APFTarget.kron F (G (leafEndM t l) o - Zo)) 1 * leafKM t l) * helpersIn) c c'‖ :=
        norm_add_le _ _
    _ ≤ 2 * ε * nF + 16 * η * nF := add_le_add hmain hrest
    _ = (2 * ε + 16 * η) * nF := by ring

theorem kron_one_one : APFTarget.kron (1 : M4) (1 : M4) = (1 : Matrix W4 W4 ℂ) := by
  ext p q
  simp only [APFTarget.kron, Matrix.one_apply]
  by_cases h : p = q
  · subst h; simp
  · rw [if_neg h]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
      simp [h2]
    · simp [h1]

theorem sum_norm_one : ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2, ‖(1 : M4) a b‖ = 4 := by
  simp [Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem the_effects_through_trees {k : ℕ} (hc : ∀ s b, ∑ j, ((isem s b).K j)ᴴ * (isem s b).K j = 1) {s0 : J}
    (t : TreeM Bt isem s0) (Q : Matrix W8 W8 ℂ) (ε : ℝ)
    (ht : ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ) (i i' : W8),
      ‖(chanS split3 t w ρ - ((wtF w : ℝ) : ℂ) • (Q * ρ * Qᴴ) : Matrix W8 W8 ℂ) i i'‖ ≤
        ε * wtF w * ∑ a, ∑ b, ‖ρ a b‖)
    (f : ∀ s', LTreeM Bt isem k s') (G : J → Fin k → M2') (hf : ∀ s' o, fullEff (f s') o = onWay4 2 (G s' o))
    (η : ℝ) (hη : 0 ≤ η) (o : Fin k) (o' : Fin 2)
    (hG : ∀ s' a b, ‖(G s' o - Matrix.single o' o' (1 : ℂ)) a b‖ ≤ η) (c c' : Fin 2 × Fin 2) :
    ‖(helpersInᴴ * fullEff (graftL t f) o * helpersIn - ((2 : ℝ) : ℂ) •
        ((Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c then (1 / 2 : ℂ) else 0)ᴴ *
          (Qᴴ * APFTarget.kron (1 : M4) (Matrix.single o' o' (1 : ℂ)) * Q) *
          (Matrix.of fun (x : W8) (c : Fin 2 × Fin 2) => if x.1 = c then (1 / 2 : ℂ) else 0)) : M4) c c'‖ ≤
      (2 * ε + 16 * η) * 4 := by
  have h := the_instrument_through_trees hc t Q ε ht (fun s' _ => G s' o) η hη o' (fun s' a b => hG s' a b)
    (1 : M4) c c'
  rw [sum_norm_one, kron_one_one] at h
  simp only [Matrix.one_mul] at h
  rw [fullEff_graft]
  simp only [hf]
  exact h

end Instrument

section Lift

variable {S : Type} {A : S → Type} {k : ℕ}

theorem lift_labelled (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (i : Fin 4) {x : S}
    (L : APFSib.Measure.LTree A sem k x) :
    ∀ s : Fin 4 → S, s i = x → ∃ T : LTreeM (JAct4 A meets) (jsem4 sem meets) k s,
      ∀ o, fullEff T o = onWay4 i (eff (APFSib.Measure.yesAt o L)) := by
  induction L with
  | leaf x o' =>
    intro s _
    refine ⟨.leaf s o', fun o => ?_⟩
    show (if o' = o then (1 : Matrix W4 W4 ℂ) else 0) =
      onWay4 i (eff (if o' = o then Tree.yes x else Tree.no x))
    by_cases h : o' = o
    · rw [if_pos h, if_pos h]
      exact (APFSib.NearCorrThm.onWay4_id i).symm
    · rw [if_neg h, if_neg h]
      exact (onWay4_nought i).symm
  | step x a child ih =>
    intro s hx
    subst hx
    have hk : ∀ j : Fin (sem (s i) a).n, ∃ T : LTreeM (JAct4 A meets) (jsem4 sem meets) k
        (Function.update s i ((sem (s i) a).next j)),
        ∀ o, fullEff T o = onWay4 i (eff (APFSib.Measure.yesAt o (child j))) :=
      fun j => ih j _ (Function.update_self _ _ _)
    choose Tc hTc using hk
    refine ⟨.step s (.inl ⟨i, a⟩) Tc, fun o => ?_⟩
    show ∑ j, (onWay4 i ((sem (s i) a).K j))ᴴ * fullEff (Tc j) o * onWay4 i ((sem (s i) a).K j) =
      onWay4 i (∑ j, ((sem (s i) a).K j)ᴴ * eff (APFSib.Measure.yesAt o (child j)) * (sem (s i) a).K j)
    rw [onWay4_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hTc j, onWay4_ct, onWay4_mul, onWay4_mul]

end Lift

end APFOne.InstrThm
