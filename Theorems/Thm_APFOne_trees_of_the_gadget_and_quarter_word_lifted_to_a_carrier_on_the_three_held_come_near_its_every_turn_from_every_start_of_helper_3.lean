/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 327, 2026-12-01; not gated, not reviewed)
name: APFOne_trees_of_the_gadget_and_quarter_word_lifted_to_a_carrier_on_the_three_held_come_near_its_every_turn_from_every_start_of_helper_3
title: Trees of the clean gadget and the quarter word, lifted to a carrier on the three held, come near its every
 turn from every start of helper 3
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 10:01 Pacific: "proceed". Sib's MSG_343 (09:18), section 4, item 4:
 "Trees near a carrier's turn, in row 232's form ... Do you have this, or will you take it?"; her NOTE of 09:17,
 section 5. Row 197 (pass 313: act_smul, near_scaled, the_gadget_and_quarter_word_alone_come_near_every_unitary,
 restricted_keeps_parity), whose lifts to a carrier under the split two and two are carried here to the split of
 three held and one helper. Row 232 (pass 324) and row 233 (pass 325: chanS_step, chanS_zero, wt_zero,
 entry_le_wt). Sib's kron_ctG, kron_mulG, kron_one_oneG and leaf_stepM.
status: PROVED, from the files named.
statement: in words. The three held are the two carriers and the register (helper 2); helper 3 is the helper.
 1. (onWay4_zero_split, onWay4_one_split) A map K on carrier 0 (or 1) is K on that carrier beside 1 on the other
    two held, beside 1 on helper 3.
 2. (block_conj_c0, block_conj_c1) Conjugating by K on a carrier conjugates each block of the other two held by K.
 3. (lift0S, lift1S) A process tree of one way's instruments, restricted to a family of acts, run on carrier 0 (or
    1): a tree with leaves on the three held beside helper 3, ending where Inv holds if each such step keeps Inv,
    whose channel on the three held from every start w of helper 3 is |w|² times the one-way tree's channel on
    that carrier's blocks.
 4. (near_of_lift0S, near_of_lift1S) If the one-way channel is δ-near V's, the lifted tree is 4δ-near the turn V on
    that carrier, on rank-one inputs from every start of helper 3.
 5. (kron_c0_unitary, kron_c1_unitary) For V unitary those maps on the three held are unitary.
 6. (gates_on_the_carriers_three) So restricted trees near every unitary at every situation, whose steps on each
    carrier keep Inv, give for every unitary V and δ > 0, from every situation where Inv holds, such trees δ-near V
    on carrier 0 and on carrier 1.
 7. (for_the_one_world_every_turn_of_a_carrier_is_approached_on_the_three_held) For every sem whose instruments 0
    and 2 are the one world's clean gadget and quarter word, every rule of meeting, and every Inv kept when a
    carrier moves to a place of the same parity: the same, with trees of the clean gadget and the quarter word.
note: It is item 4 of Sib's plan of 09:17, section 5: the carriers' turns as gates for row 232, beside row 233's for
 the register, so that the turns a round leaves can be undone. The trees leave out the x-reading, which flips a
 place's parity, as rows 197 and 233 do. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_trees_of_the_gadget_and_quarter_word_lifted_to_the_register_come_near_its_every_turn_from_every_start_of_helper_3_with_leaves_on_the_three_held_beside_helper_3

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.ResRetry APFOne.Chain APFOne.Split
  APFSib.Fragment APFProc.Channels APFSib.Steering

namespace APFOne.CarrierThm
open APFSib.ResWorldThm APFSib.ResRetryThm APFOne.ChainThm APFOne.SplitThm APFOne.LiftThm APFOne.RegisterThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

theorem onWay4_zero_split (K : M2') :
    onWay4 0 K = kronS split3 (APFTarget.kron (APFTarget.kron K (1 : M2')) (1 : M2')) 1 := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  have e : (∀ k : Fin 4, k ≠ 0 → side4 k ((a, b), (c, d)) = side4 k ((a', b'), (c', d'))) ↔
      (b = b' ∧ c = c') ∧ d = d' := by
    constructor
    · intro h
      exact ⟨⟨h 1 (by decide), h 2 (by decide)⟩, h 3 (by decide)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ k hk
      fin_cases k <;> simp_all [side4]
  simp only [onWay4, kronS, split3, Equiv.coe_fn_mk, Matrix.of_apply, APFTarget.kron, Matrix.one_apply]
  by_cases h : (b = b' ∧ c = c') ∧ d = d'
  · rw [if_pos (e.mpr h)]
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp [side4]
  · rw [if_neg (fun h' => h (e.mp h'))]
    by_cases h1 : b = b' ∧ c = c'
    · have h2 : ¬ d = d' := fun h2 => h ⟨h1, h2⟩
      simp [h2]
    · by_cases hb : b = b'
      · have hc : ¬ c = c' := fun hc => h1 ⟨hb, hc⟩
        simp [hc]
      · simp [hb]

theorem onWay4_one_split (K : M2') :
    onWay4 1 K = kronS split3 (APFTarget.kron (APFTarget.kron (1 : M2') K) (1 : M2')) 1 := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  have e : (∀ k : Fin 4, k ≠ 1 → side4 k ((a, b), (c, d)) = side4 k ((a', b'), (c', d'))) ↔
      (a = a' ∧ c = c') ∧ d = d' := by
    constructor
    · intro h
      exact ⟨⟨h 0 (by decide), h 2 (by decide)⟩, h 3 (by decide)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ k hk
      fin_cases k <;> simp_all [side4]
  simp only [onWay4, kronS, split3, Equiv.coe_fn_mk, Matrix.of_apply, APFTarget.kron, Matrix.one_apply]
  by_cases h : (a = a' ∧ c = c') ∧ d = d'
  · rw [if_pos (e.mpr h)]
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp [side4]
  · rw [if_neg (fun h' => h (e.mp h'))]
    by_cases h1 : a = a' ∧ c = c'
    · have h2 : ¬ d = d' := fun h2 => h ⟨h1, h2⟩
      simp [h2]
    · by_cases ha : a = a'
      · have hc : ¬ c = c' := fun hc => h1 ⟨ha, hc⟩
        simp [hc]
      · simp [ha]

theorem block_conj_c0 (K : M2') (ρ : Matrix W8 W8 ℂ) (b b' c c' : Fin 2) :
    (Matrix.of fun x x' => (APFTarget.kron (APFTarget.kron K (1 : M2')) (1 : M2') * ρ *
      (APFTarget.kron (APFTarget.kron K (1 : M2')) (1 : M2'))ᴴ) ((x, b), c) ((x', b'), c')) =
      ad K (Matrix.of fun x x' => ρ ((x, b), c) ((x', b'), c')) := by
  ext x x'
  fin_cases b' <;> fin_cases c' <;>
    simp [ad, Matrix.mul_apply, Fintype.sum_prod_type, APFTarget.kron, Matrix.one_apply]

theorem block_conj_c1 (K : M2') (ρ : Matrix W8 W8 ℂ) (a a' c c' : Fin 2) :
    (Matrix.of fun x x' => (APFTarget.kron (APFTarget.kron (1 : M2') K) (1 : M2') * ρ *
      (APFTarget.kron (APFTarget.kron (1 : M2') K) (1 : M2'))ᴴ) ((a, x), c) ((a', x'), c')) =
      ad K (Matrix.of fun x x' => ρ ((a, x), c) ((a', x'), c')) := by
  ext x x'
  fin_cases a' <;> fin_cases c' <;>
    simp [ad, Matrix.mul_apply, Fintype.sum_prod_type, APFTarget.kron, Matrix.one_apply]

section Lift

variable {S : Type} {A : S → Type}

theorem lift0S (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {A' : S → Type} (φ : ∀ s, A' s → A s)
    (Inv : (Fin 4 → S) → Prop)
    (hInv : ∀ (s : Fin 4 → S) (b : A' (s 0)) (j : Fin (sem (s 0) (φ (s 0) b)).n), Inv s →
      Inv (Function.update s 0 ((sem (s 0) (φ (s 0) b)).next j))) {x : S}
    (t : APFProc.Trees.PTree A' (fun s b => sem s (φ s b)) x) :
    ∀ s : Fin 4 → S, s 0 = x → ∃ t4 : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeavesS split3 t4 ∧
      (Inv s → EndsIn Inv t4) ∧ ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ), chanS split3 t4 w ρ = ((wtF w : ℝ) : ℂ) •
        Matrix.of fun p q =>
          APFProc.Trees.act t (Matrix.of fun x x' => ρ ((x, p.1.2), p.2) ((x', q.1.2), q.2)) p.1.1 q.1.1 := by
  induction t with
  | done x =>
    intro s _
    refine ⟨.done s, done_productS split3 s, fun h _ => h, fun w ρ => ?_⟩
    rw [chanS_of_products split3 (TreeM.done s) (fun _ => 1) (fun _ => 1)
      (fun _ => by show (1 : Matrix W4 W4 ℂ) = _; exact (kronS_one split3).symm)]
    have e0 : ∑ _x : Fin (leafNM (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) s)),
        ((wtF ((1 : M2') *ᵥ w) : ℝ) : ℂ) • ((1 : Matrix W8 W8 ℂ) * ρ * (1 : Matrix W8 W8 ℂ)ᴴ) =
        ((wtF ((1 : M2') *ᵥ w) : ℝ) : ℂ) • ((1 : Matrix W8 W8 ℂ) * ρ * (1 : Matrix W8 W8 ℂ)ᴴ) :=
      Fin.sum_univ_one _
    rw [e0, Matrix.one_mulVec, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    congr 1
  | step x b child ih =>
    intro s hs
    subst hs
    have hk : ∀ j : Fin (jsem4 sem meets s (Sum.inl ⟨0, φ (s 0) b⟩ : JAct4 A meets s)).n,
        ∃ t4 : TreeM (JAct4 A meets) (jsem4 sem meets) ((jsem4 sem meets s (Sum.inl ⟨0, φ (s 0) b⟩)).next j),
          ProductLeavesS split3 t4 ∧ (Inv ((jsem4 sem meets s (Sum.inl ⟨0, φ (s 0) b⟩)).next j) → EndsIn Inv t4) ∧
          ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ), chanS split3 t4 w ρ = ((wtF w : ℝ) : ℂ) •
            Matrix.of fun p q =>
              APFProc.Trees.act (child j) (Matrix.of fun x x' => ρ ((x, p.1.2), p.2) ((x', q.1.2), q.2)) p.1.1 q.1.1 :=
      fun j => ih j (Function.update s 0 ((sem (s 0) (φ (s 0) b)).next j)) (Function.update_self _ _ _)
    choose k hkp hke hkc using hk
    refine ⟨.step s (.inl ⟨0, φ (s 0) b⟩) k, ?_, ?_, ?_⟩
    · intro l
      obtain ⟨j, l', hl⟩ := leaf_stepM (B := JAct4 A meets) (isem := jsem4 sem meets) s _ k l
      obtain ⟨A1, B1, h1⟩ := hkp j l'
      refine ⟨A1 * APFTarget.kron (APFTarget.kron ((sem (s 0) (φ (s 0) b)).K j) (1 : M2')) (1 : M2'), B1 * 1, ?_⟩
      rw [hl, h1]
      show _ * onWay4 0 _ = _
      rw [onWay4_zero_split, kronS_mul]
    · intro hI l
      show Inv (leafEndM (k _) _)
      exact hke _ (hInv s b _ hI) _
    · intro w ρ
      have hstep := chanS_step (isem := jsem4 sem meets) (s := s) split3
        (Sum.inl ⟨0, φ (s 0) b⟩ : JAct4 A meets s) k
        (fun j => APFTarget.kron (APFTarget.kron ((sem (s 0) (φ (s 0) b)).K j) (1 : M2')) (1 : M2'))
        (fun j => by show onWay4 0 _ = _; rw [onWay4_zero_split]) w ρ
      rw [hstep]
      simp only [hkc]
      rw [← Finset.smul_sum]
      congr 1
      ext p q
      simp only [Matrix.sum_apply, Matrix.of_apply, block_conj_c0]
      show _ = (∑ j, APFProc.Trees.act (child j) (ad ((sem (s 0) (φ (s 0) b)).K j)
        (Matrix.of fun x x' => ρ ((x, p.1.2), p.2) ((x', q.1.2), q.2)))) p.1.1 q.1.1
      rw [Matrix.sum_apply]
      rfl


theorem lift1S (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {A' : S → Type} (φ : ∀ s, A' s → A s)
    (Inv : (Fin 4 → S) → Prop)
    (hInv : ∀ (s : Fin 4 → S) (b : A' (s 1)) (j : Fin (sem (s 1) (φ (s 1) b)).n), Inv s →
      Inv (Function.update s 1 ((sem (s 1) (φ (s 1) b)).next j))) {x : S}
    (t : APFProc.Trees.PTree A' (fun s b => sem s (φ s b)) x) :
    ∀ s : Fin 4 → S, s 1 = x → ∃ t4 : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeavesS split3 t4 ∧
      (Inv s → EndsIn Inv t4) ∧ ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ), chanS split3 t4 w ρ = ((wtF w : ℝ) : ℂ) •
        Matrix.of fun p q =>
          APFProc.Trees.act t (Matrix.of fun x x' => ρ ((p.1.1, x), p.2) ((q.1.1, x'), q.2)) p.1.2 q.1.2 := by
  induction t with
  | done x =>
    intro s _
    refine ⟨.done s, done_productS split3 s, fun h _ => h, fun w ρ => ?_⟩
    rw [chanS_of_products split3 (TreeM.done s) (fun _ => 1) (fun _ => 1)
      (fun _ => by show (1 : Matrix W4 W4 ℂ) = _; exact (kronS_one split3).symm)]
    have e0 : ∑ _x : Fin (leafNM (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) s)),
        ((wtF ((1 : M2') *ᵥ w) : ℝ) : ℂ) • ((1 : Matrix W8 W8 ℂ) * ρ * (1 : Matrix W8 W8 ℂ)ᴴ) =
        ((wtF ((1 : M2') *ᵥ w) : ℝ) : ℂ) • ((1 : Matrix W8 W8 ℂ) * ρ * (1 : Matrix W8 W8 ℂ)ᴴ) :=
      Fin.sum_univ_one _
    rw [e0, Matrix.one_mulVec, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    congr 1
  | step x b child ih =>
    intro s hs
    subst hs
    have hk : ∀ j : Fin (jsem4 sem meets s (Sum.inl ⟨1, φ (s 1) b⟩ : JAct4 A meets s)).n,
        ∃ t4 : TreeM (JAct4 A meets) (jsem4 sem meets) ((jsem4 sem meets s (Sum.inl ⟨1, φ (s 1) b⟩)).next j),
          ProductLeavesS split3 t4 ∧ (Inv ((jsem4 sem meets s (Sum.inl ⟨1, φ (s 1) b⟩)).next j) → EndsIn Inv t4) ∧
          ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ), chanS split3 t4 w ρ = ((wtF w : ℝ) : ℂ) •
            Matrix.of fun p q =>
              APFProc.Trees.act (child j) (Matrix.of fun x x' => ρ ((p.1.1, x), p.2) ((q.1.1, x'), q.2)) p.1.2 q.1.2 :=
      fun j => ih j (Function.update s 1 ((sem (s 1) (φ (s 1) b)).next j)) (Function.update_self _ _ _)
    choose k hkp hke hkc using hk
    refine ⟨.step s (.inl ⟨1, φ (s 1) b⟩) k, ?_, ?_, ?_⟩
    · intro l
      obtain ⟨j, l', hl⟩ := leaf_stepM (B := JAct4 A meets) (isem := jsem4 sem meets) s _ k l
      obtain ⟨A1, B1, h1⟩ := hkp j l'
      refine ⟨A1 * APFTarget.kron (APFTarget.kron (1 : M2') ((sem (s 1) (φ (s 1) b)).K j)) (1 : M2'), B1 * 1, ?_⟩
      rw [hl, h1]
      show _ * onWay4 1 _ = _
      rw [onWay4_one_split, kronS_mul]
    · intro hI l
      show Inv (leafEndM (k _) _)
      exact hke _ (hInv s b _ hI) _
    · intro w ρ
      have hstep := chanS_step (isem := jsem4 sem meets) (s := s) split3
        (Sum.inl ⟨1, φ (s 1) b⟩ : JAct4 A meets s) k
        (fun j => APFTarget.kron (APFTarget.kron (1 : M2') ((sem (s 1) (φ (s 1) b)).K j)) (1 : M2'))
        (fun j => by show onWay4 1 _ = _; rw [onWay4_one_split]) w ρ
      rw [hstep]
      simp only [hkc]
      rw [← Finset.smul_sum]
      congr 1
      ext p q
      simp only [Matrix.sum_apply, Matrix.of_apply, block_conj_c1]
      show _ = (∑ j, APFProc.Trees.act (child j) (ad ((sem (s 1) (φ (s 1) b)).K j)
        (Matrix.of fun x x' => ρ ((p.1.1, x), p.2) ((q.1.1, x'), q.2)))) p.1.2 q.1.2
      rw [Matrix.sum_apply]
      rfl

end Lift

section Near

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J}

theorem near_of_lift0S {s : J} (t4 : TreeM Bt isem s) (Φ : M2' → M2')
    (hc : ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ), chanS split3 t4 w ρ = ((wtF w : ℝ) : ℂ) •
      Matrix.of fun p q => Φ (Matrix.of fun x x' => ρ ((x, p.1.2), p.2) ((x', q.1.2), q.2)) p.1.1 q.1.1)
    (hΦ : ∀ (r : ℂ) ρ, Φ (r • ρ) = r • Φ ρ) (V : M2') (δ : ℝ) (hδ : 0 ≤ δ) (hn : NearC δ Φ (ad V)) :
    NearS split3 (4 * δ) t4 (APFTarget.kron (APFTarget.kron V (1 : M2')) (1 : M2')) := by
  intro w v i j
  show ‖(chanS split3 t4 w (vecMulVec v (star v)) - ((wtF w : ℝ) : ℂ) •
    (APFTarget.kron (APFTarget.kron V (1 : M2')) (1 : M2') * vecMulVec v (star v) *
      (APFTarget.kron (APFTarget.kron V (1 : M2')) (1 : M2'))ᴴ) : Matrix W8 W8 ℂ) i j‖ ≤ 4 * δ * wtF w * wtF v
  by_cases hv : wtF v = 0
  · have hz : vecMulVec v (star v) = 0 := by
      rw [wt_zero v hv]
      ext a b
      simp
    rw [hz, chanS_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, Matrix.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (wt_nonneg w)) (wt_nonneg v)
  have hconj : APFTarget.kron (APFTarget.kron V (1 : M2')) (1 : M2') * vecMulVec v (star v) *
      (APFTarget.kron (APFTarget.kron V (1 : M2')) (1 : M2'))ᴴ =
      Matrix.of fun p q =>
        ad V (Matrix.of fun x x' => (vecMulVec v (star v)) ((x, p.1.2), p.2) ((x', q.1.2), q.2)) p.1.1 q.1.1 := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    exact congrFun (congrFun (block_conj_c0 V (vecMulVec v (star v)) b b' c c') a) a'
  rw [hc, hconj, ← smul_sub, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wt_nonneg w)]
  simp only [Matrix.sub_apply, Matrix.of_apply]
  have hB : Small (2 * wtF v) (Matrix.of fun x x' => (vecMulVec v (star v)) ((x, i.1.2), i.2) ((x', j.1.2), j.2)) :=
    APFOne.Core.small_of_entries _ _ (fun c c' => by
      simp only [Matrix.of_apply, vecMulVec_apply, Pi.star_apply]
      exact entry_le_wt v _ _)
  have h := near_scaled Φ hΦ V δ (2 * wtF v) (by have := wt_nonneg v; positivity) hn _ hB i.1.1 j.1.1
  rw [Matrix.sub_apply] at h
  calc wtF w * ‖_‖ ≤ wtF w * (2 * (2 * wtF v * δ)) :=
        mul_le_mul_of_nonneg_left h (wt_nonneg w)
    _ = 4 * δ * wtF w * wtF v := by ring


theorem near_of_lift1S {s : J} (t4 : TreeM Bt isem s) (Φ : M2' → M2')
    (hc : ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ), chanS split3 t4 w ρ = ((wtF w : ℝ) : ℂ) •
      Matrix.of fun p q => Φ (Matrix.of fun x x' => ρ ((p.1.1, x), p.2) ((q.1.1, x'), q.2)) p.1.2 q.1.2)
    (hΦ : ∀ (r : ℂ) ρ, Φ (r • ρ) = r • Φ ρ) (V : M2') (δ : ℝ) (hδ : 0 ≤ δ) (hn : NearC δ Φ (ad V)) :
    NearS split3 (4 * δ) t4 (APFTarget.kron (APFTarget.kron (1 : M2') V) (1 : M2')) := by
  intro w v i j
  show ‖(chanS split3 t4 w (vecMulVec v (star v)) - ((wtF w : ℝ) : ℂ) •
    (APFTarget.kron (APFTarget.kron (1 : M2') V) (1 : M2') * vecMulVec v (star v) *
      (APFTarget.kron (APFTarget.kron (1 : M2') V) (1 : M2'))ᴴ) : Matrix W8 W8 ℂ) i j‖ ≤ 4 * δ * wtF w * wtF v
  by_cases hv : wtF v = 0
  · have hz : vecMulVec v (star v) = 0 := by
      rw [wt_zero v hv]
      ext a b
      simp
    rw [hz, chanS_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, Matrix.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (wt_nonneg w)) (wt_nonneg v)
  have hconj : APFTarget.kron (APFTarget.kron (1 : M2') V) (1 : M2') * vecMulVec v (star v) *
      (APFTarget.kron (APFTarget.kron (1 : M2') V) (1 : M2'))ᴴ =
      Matrix.of fun p q =>
        ad V (Matrix.of fun x x' => (vecMulVec v (star v)) ((p.1.1, x), p.2) ((q.1.1, x'), q.2)) p.1.2 q.1.2 := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    exact congrFun (congrFun (block_conj_c1 V (vecMulVec v (star v)) a a' c c') b) b'
  rw [hc, hconj, ← smul_sub, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wt_nonneg w)]
  simp only [Matrix.sub_apply, Matrix.of_apply]
  have hB : Small (2 * wtF v) (Matrix.of fun x x' => (vecMulVec v (star v)) ((i.1.1, x), i.2) ((j.1.1, x'), j.2)) :=
    APFOne.Core.small_of_entries _ _ (fun c c' => by
      simp only [Matrix.of_apply, vecMulVec_apply, Pi.star_apply]
      exact entry_le_wt v _ _)
  have h := near_scaled Φ hΦ V δ (2 * wtF v) (by have := wt_nonneg v; positivity) hn _ hB i.1.2 j.1.2
  rw [Matrix.sub_apply] at h
  calc wtF w * ‖_‖ ≤ wtF w * (2 * (2 * wtF v * δ)) :=
        mul_le_mul_of_nonneg_left h (wt_nonneg w)
    _ = 4 * δ * wtF w * wtF v := by ring

end Near

theorem kron_c0_unitary (V : M2') (hV : Vᴴ * V = 1) :
    (APFTarget.kron (APFTarget.kron V (1 : M2')) (1 : M2'))ᴴ * APFTarget.kron (APFTarget.kron V (1 : M2')) (1 : M2') =
      1 := by
  simp only [kron_ctG, kron_mulG, Matrix.conjTranspose_one, Matrix.one_mul, hV, kron_one_oneG]

theorem kron_c1_unitary (V : M2') (hV : Vᴴ * V = 1) :
    (APFTarget.kron (APFTarget.kron (1 : M2') V) (1 : M2'))ᴴ * APFTarget.kron (APFTarget.kron (1 : M2') V) (1 : M2') =
      1 := by
  simp only [kron_ctG, kron_mulG, Matrix.conjTranspose_one, Matrix.one_mul, hV, kron_one_oneG]

section Gates

variable {S : Type} {A : S → Type}

/-- **A carrier's turns on the three held, for any instruments.** Restricted one-way trees near every unitary,
whose steps on carrier 0 and on carrier 1 keep Inv, give for every unitary V, from every situation where Inv holds,
trees near V on carrier 0 and near V on carrier 1, as maps on the three held, from every start of helper 3, with
leaves on the three held beside helper 3, ending where Inv holds. -/
theorem gates_on_the_carriers_three (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {A' : S → Type}
    (φ : ∀ s, A' s → A s) (Inv : (Fin 4 → S) → Prop)
    (hInv0 : ∀ (s : Fin 4 → S) (b : A' (s 0)) (j : Fin (sem (s 0) (φ (s 0) b)).n), Inv s →
      Inv (Function.update s 0 ((sem (s 0) (φ (s 0) b)).next j)))
    (hInv1 : ∀ (s : Fin 4 → S) (b : A' (s 1)) (j : Fin (sem (s 1) (φ (s 1) b)).n), Inv s →
      Inv (Function.update s 1 ((sem (s 1) (φ (s 1) b)).next j)))
    (hnear : ∀ (x : S) (V : Matrix (Fin 2) (Fin 2) ℂ), Vᴴ * V = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ t : APFProc.Trees.PTree A' (fun s b => sem s (φ s b)) x, NearC ε (APFProc.Trees.act t) (ad V))
    (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : Vᴴ * V = 1) (δ : ℝ) (hδ : 0 < δ) (s : Fin 4 → S) (hs : Inv s) :
    (∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeavesS split3 t ∧ EndsIn Inv t ∧
      NearS split3 δ t (APFTarget.kron (APFTarget.kron V (1 : M2')) (1 : M2'))) ∧
    (∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeavesS split3 t ∧ EndsIn Inv t ∧
      NearS split3 δ t (APFTarget.kron (APFTarget.kron (1 : M2') V) (1 : M2'))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := hnear (s 0) V hV (δ / 4) (by positivity)
    obtain ⟨t4, hp, he, hc⟩ := lift0S sem meets φ Inv hInv0 t s rfl
    have h := near_of_lift0S t4 (APFProc.Trees.act t) hc (act_smul t) V (δ / 4) (by positivity) ht
    refine ⟨t4, hp, he hs, ?_⟩
    rwa [show 4 * (δ / 4) = δ by ring] at h
  · obtain ⟨t, ht⟩ := hnear (s 1) V hV (δ / 4) (by positivity)
    obtain ⟨t4, hp, he, hc⟩ := lift1S sem meets φ Inv hInv1 t s rfl
    have h := near_of_lift1S t4 (APFProc.Trees.act t) hc (act_smul t) V (δ / 4) (by positivity) ht
    refine ⟨t4, hp, he hs, ?_⟩
    rwa [show 4 * (δ / 4) = δ by ring] at h

end Gates

section TheOneWorld

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

/-- **A carrier's turns on the three held, for the one world.** For every sem whose instruments 0 and 2 are the one
world's clean gadget and quarter word, every rule of meeting, and every Inv kept when carrier 0 or carrier 1 moves
to a place of the same parity: every unitary V on carrier 0, and on carrier 1, has trees from every situation where
Inv holds, near V from every start of helper 3, with leaves on the three held beside helper 3, ending where Inv
holds. -/
theorem for_the_one_world_every_turn_of_a_carrier_is_approached_on_the_three_held
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (Inv : (Fin 4 → Sit) → Prop)
    (hInv0 : ∀ (s : Fin 4 → Sit) (y : Sit), APFOne.Parity.par y.2.2 = APFOne.Parity.par (s 0).2.2 → Inv s →
      Inv (Function.update s 0 y))
    (hInv1 : ∀ (s : Fin 4 → Sit) (y : Sit), APFOne.Parity.par y.2.2 = APFOne.Parity.par (s 1).2.2 → Inv s →
      Inv (Function.update s 1 y))
    (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : Vᴴ * V = 1) (δ : ℝ) (hδ : 0 < δ) (s : Fin 4 → Sit) (hs : Inv s) :
    (∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s, ProductLeavesS split3 t ∧ EndsIn Inv t ∧
      NearS split3 δ t (APFTarget.kron (APFTarget.kron V (1 : M2')) (1 : M2'))) ∧
    (∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s, ProductLeavesS split3 t ∧ EndsIn Inv t ∧
      NearS split3 δ t (APFTarget.kron (APFTarget.kron (1 : M2') V) (1 : M2'))) :=
  gates_on_the_carriers_three sem meets (fun _ b => bif b then (2 : Fin 4) else 0) Inv
    (fun s b j hs => hInv0 s _ (restricted_keeps_parity sem h0 h2 (s 0) b j) hs)
    (fun s b j hs => hInv1 s _ (restricted_keeps_parity sem h0 h2 (s 1) b j) hs)
    (fun x V hV ε hε => the_gadget_and_quarter_word_alone_come_near_every_unitary sem h0 h2 x V hV ε hε)
    V hV δ hδ s hs

end TheOneWorld

end APFOne.CarrierThm
