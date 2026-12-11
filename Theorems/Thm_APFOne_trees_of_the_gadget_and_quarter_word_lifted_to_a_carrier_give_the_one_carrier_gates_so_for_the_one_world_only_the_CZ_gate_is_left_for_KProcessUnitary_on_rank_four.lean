/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 313, 2026-11-30; not gated, not reviewed)
name: APFOne_trees_of_the_gadget_and_quarter_word_lifted_to_a_carrier_give_the_one_carrier_gates_so_for_the_one_world_only_the_CZ_gate_is_left_for_KProcessUnitary_on_rank_four
title: Trees of the clean gadget and the quarter word, lifted to a carrier, give the one-carrier gates; so for the
 one world only the CZ gate is left for KProcessUnitary on rank four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 12:23 Pacific: "proceed". Sib's MATCHED_READING of 12:25, point 3:
 the one-carrier turns are the builder's or hers; this seat's MSG_298 (12:35) takes them. Row 173 (pass 304:
 gadget_turn_shape, gadgetCoin_fit, quarterRaw_chan_shape, ad_of_sandwich, worldGadget_eq, and its world's sem),
 APFProc's every_unitary_is_approached_by_a_process_tree (pass 295), row 182 (pass 308: par, par_vadd,
 qw_success_even), Sib's resource world (onWay4_zero, onWay4_one, leaf_stepM, kron_mulG, sum_fin_sigma), the
 steering file's Small lemmas (small_smul, small_entries) and APFOne.Core.small_of_entries, and this seat's rows 192
 (world_hG), 193 (the chaining) and 194 (the_joint_fragment_meets_process_saturation).
status: PROVED, from the files named; the last theorem is conditional on the CZ gate trees alone.
statement: in words.
 1. (chanW_step) A step whose branch maps are A ⊗ 1, carriers beside helpers, acts on the carriers as its branches'
    trees, each after A ρ Aᴴ, from the same start of the helpers.
 2. (block_conj0, block_conj1) Conjugating by K on one carrier conjugates each block of the other carrier by K.
 3. (act_smul) A process tree's channel is homogeneous.
 4. (lift0, lift1) A process tree of one way's instruments, restricted to a family of acts, run on carrier c (or t) of
    the four numbers: a tree with product leaves, ending where Inv holds if each such step keeps Inv, whose carriers'
    channel from every start w of the helpers is |w|² times the one-way tree's channel on that carrier's blocks.
 5. (near_scaled, near_of_lift0, near_of_lift1) If the one-way channel is δ-near V's on forms (NearC), the lifted
    tree is 4δ-near V ⊗ 1 (or 1 ⊗ V) on rank-one inputs from every start of the helpers.
 6. (gates_on_one_carrier) So restricted trees near every unitary at every situation, whose steps keep Inv, give
    row 193's hypotheses hleft and hright.
 7. (the_gadget_and_quarter_word_alone_come_near_every_unitary, restricted_keeps_parity) For the one world's sem,
    trees of the clean gadget and the quarter word alone come as near as one likes to every unitary at every
    situation (row 173's proof, over those two acts), and every branch of either keeps the place's parity.
 8. (for_the_one_world_given_trees_near_CZ_the_joint_fragment_meets_KProcessUnitary_on_rank_four) For the one world's
    sem and any rule of meeting: given trees near CZ from every situation whose two carriers share a parity, with
    product leaves ending where they still share it, the joint fragment at every such s0 has a sound representation
    of rank four with ProcessRep, the state clause and KProcessUnitary.
note: The x-reading moves a number by one and so flips its place's parity, on rank-one branches; it is left out of
 the one-carrier trees for that reason. The CZ gate trees are Sib's (her MATCHED_READING of 12:25, point 2). No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_given_trees_near_each_gate_the_joint_fragment_of_the_world_of_two_carriers_and_two_helpers_meets_KProcessUnitary_on_rank_four_and_for_the_one_world_hG_is_met
import Theorems.Thm_APFOne_the_one_worlds_four_instruments_meet_the_closure_reading_and_their_process_trees_come_near_every_unitary_at_every_situation
import Theorems.Thm_APFOne_the_tuple_laws_with_conjugation_by_every_unitary_and_a_weak_reading_of_strength_from_a_third_to_two_thirds_other_than_a_half_hold_every_POVM_at_every_situation
import Theorems.Thm_APFOne_a_number_kept_keeps_the_parity_of_its_place_so_two_carriers_at_places_of_opposite_parity_never_come_nearer_than_a_half_to_CNOT

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm APFSib.CZResource APFSib.ResRetry
  APFOne.Chain APFOne.ChainThm APFProc.Channels APFSib.Steering

namespace APFOne.LiftThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section Generic

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J}

theorem chanW_step {s : J} (b : Bt s) (child : (j : Fin (isem s b).n) → TreeM Bt isem ((isem s b).next j))
    (Am : Fin (isem s b).n → M4) (hK : ∀ j, (isem s b).K j = APFTarget.kron (Am j) 1)
    (w : Fin 2 × Fin 2 → ℂ) (ρ : M4) :
    chanW (TreeM.step s b child) w ρ = ∑ j, chanW (child j) w (Am j * ρ * (Am j)ᴴ) := by
  unfold chanW
  rw [Fintype.sum_prod_type]
  show ∑ l : Fin (∑ j, leafNM (child j)), _ = _
  rw [APFSib.ResRetryThm.sum_fin_sigma]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun l' _ => Finset.sum_congr rfl (fun h _ => ?_))
  have e1 : leafKM (TreeM.step s b child) (finSigmaFinEquiv ⟨j, l'⟩) = leafKM (child j) l' * (isem s b).K j := by
    simp only [leafKM]
    rw [Equiv.symm_apply_apply]
  have e2 : readOut h * leafKM (TreeM.step s b child) (finSigmaFinEquiv ⟨j, l'⟩) * resIn w =
      readOut h * leafKM (child j) l' * resIn w * Am j := by
    rw [e1, hK, Matrix.mul_assoc (readOut h), Matrix.mul_assoc, kron_resIn, Matrix.one_mulVec]
    simp only [Matrix.mul_assoc]
  rw [e2, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Generic

section Blocks

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

theorem block_conj0 (K : M2') (ρ : M4) (b b' : Fin 2) :
    (Matrix.of fun c c' => (APFTarget.kron K (1 : M2') * ρ * (APFTarget.kron K (1 : M2'))ᴴ) (c, b) (c', b')) =
      ad K (Matrix.of fun c c' => ρ (c, b) (c', b')) := by
  ext c c'
  fin_cases b' <;> simp [ad, Matrix.mul_apply, Fintype.sum_prod_type, APFTarget.kron, Matrix.one_apply]

theorem block_conj1 (K : M2') (ρ : M4) (a a' : Fin 2) :
    (Matrix.of fun c c' => (APFTarget.kron (1 : M2') K * ρ * (APFTarget.kron (1 : M2') K)ᴴ) (a, c) (a', c')) =
      ad K (Matrix.of fun c c' => ρ (a, c) (a', c')) := by
  ext c c'
  fin_cases a' <;> simp [ad, Matrix.mul_apply, Fintype.sum_prod_type, APFTarget.kron, Matrix.one_apply]

end Blocks

section Lift

variable {S : Type} {A : S → Type}

theorem act_smul {A' : S → Type} {sem' : ∀ s, A' s → Inst S} {x : S} (t : APFProc.Trees.PTree A' sem' x)
    (r : ℂ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : APFProc.Trees.act t (r • ρ) = r • APFProc.Trees.act t ρ := by
  induction t generalizing ρ with
  | done s => rfl
  | step s a child ih =>
    show ∑ j, APFProc.Trees.act (child j) (ad ((sem' s a).K j) (r • ρ)) =
      r • ∑ j, APFProc.Trees.act (child j) (ad ((sem' s a).K j) ρ)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e : ad ((sem' s a).K j) (r • ρ) = r • ad ((sem' s a).K j) ρ := by
      simp only [ad, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, ih]

theorem lift0 (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {A' : S → Type} (φ : ∀ s, A' s → A s)
    (Inv : (Fin 4 → S) → Prop)
    (hInv : ∀ (s : Fin 4 → S) (b : A' (s 0)) (j : Fin (sem (s 0) (φ (s 0) b)).n), Inv s →
      Inv (Function.update s 0 ((sem (s 0) (φ (s 0) b)).next j))) {x : S}
    (t : APFProc.Trees.PTree A' (fun s b => sem s (φ s b)) x) :
    ∀ s : Fin 4 → S, s 0 = x → ∃ t4 : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeaves t4 ∧
      (Inv s → EndsIn Inv t4) ∧ ∀ (w : Fin 2 × Fin 2 → ℂ) (ρ : M4), chanW t4 w ρ = ((startWeight w : ℝ) : ℂ) •
        Matrix.of fun p q => APFProc.Trees.act t (Matrix.of fun c c' => ρ (c, p.2) (c', q.2)) p.1 q.1 := by
  induction t with
  | done x =>
    intro s _
    refine ⟨.done s, done_product s, fun h _ => h, fun w ρ => ?_⟩
    rw [chanW_of_products (TreeM.done s) (fun _ => 1) (fun _ => 1)
      (fun _ => by show (1 : Matrix W4 W4 ℂ) = _; exact kron_one_one4.symm)]
    have e0 : ∑ _x : Fin (leafNM (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) s)),
        ((startWeight ((1 : M4) *ᵥ w) : ℝ) : ℂ) • ((1 : M4) * ρ * (1 : M4)ᴴ) =
        ((startWeight ((1 : M4) *ᵥ w) : ℝ) : ℂ) • ((1 : M4) * ρ * (1 : M4)ᴴ) := Fin.sum_univ_one _
    rw [e0, Matrix.one_mulVec, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    congr 1
  | step x b child ih =>
    intro s hs
    subst hs
    have hk : ∀ j : Fin (jsem4 sem meets s (Sum.inl ⟨0, φ (s 0) b⟩ : JAct4 A meets s)).n,
        ∃ t4 : TreeM (JAct4 A meets) (jsem4 sem meets) ((jsem4 sem meets s (Sum.inl ⟨0, φ (s 0) b⟩)).next j),
          ProductLeaves t4 ∧ (Inv ((jsem4 sem meets s (Sum.inl ⟨0, φ (s 0) b⟩)).next j) → EndsIn Inv t4) ∧
          ∀ (w : Fin 2 × Fin 2 → ℂ) (ρ : M4), chanW t4 w ρ = ((startWeight w : ℝ) : ℂ) •
            Matrix.of fun p q => APFProc.Trees.act (child j) (Matrix.of fun c c' => ρ (c, p.2) (c', q.2)) p.1 q.1 :=
      fun j => ih j (Function.update s 0 ((sem (s 0) (φ (s 0) b)).next j)) (Function.update_self _ _ _)
    choose k hkp hke hkc using hk
    refine ⟨.step s (.inl ⟨0, φ (s 0) b⟩) k, ?_, ?_, ?_⟩
    · intro l
      obtain ⟨j, l', hl⟩ := leaf_stepM (B := JAct4 A meets) (isem := jsem4 sem meets) s _ k l
      obtain ⟨A1, B1, h1⟩ := hkp j l'
      refine ⟨A1 * APFTarget.kron ((sem (s 0) (φ (s 0) b)).K j) (1 : Matrix (Fin 2) (Fin 2) ℂ), B1 * 1, ?_⟩
      rw [hl, h1]
      show _ * onWay4 0 _ = _
      rw [onWay4_zero, kron_mulG]
    · intro hI l
      show Inv (leafEndM (k _) _)
      exact hke _ (hInv s b _ hI) _
    · intro w ρ
      have hstep := chanW_step (isem := jsem4 sem meets) (s := s) (Sum.inl ⟨0, φ (s 0) b⟩ : JAct4 A meets s) k
        (fun j => APFTarget.kron ((sem (s 0) (φ (s 0) b)).K j) (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (fun j => by show onWay4 0 _ = _; rw [onWay4_zero]) w ρ
      rw [hstep]
      simp only [hkc]
      rw [← Finset.smul_sum]
      congr 1
      ext p q
      simp only [Matrix.sum_apply, Matrix.of_apply, block_conj0]
      show _ = (∑ j, APFProc.Trees.act (child j) (ad ((sem (s 0) (φ (s 0) b)).K j)
        (Matrix.of fun c c' => ρ (c, p.2) (c', q.2)))) p.1 q.1
      rw [Matrix.sum_apply]
      rfl

theorem lift1 (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {A' : S → Type} (φ : ∀ s, A' s → A s)
    (Inv : (Fin 4 → S) → Prop)
    (hInv : ∀ (s : Fin 4 → S) (b : A' (s 1)) (j : Fin (sem (s 1) (φ (s 1) b)).n), Inv s →
      Inv (Function.update s 1 ((sem (s 1) (φ (s 1) b)).next j))) {x : S}
    (t : APFProc.Trees.PTree A' (fun s b => sem s (φ s b)) x) :
    ∀ s : Fin 4 → S, s 1 = x → ∃ t4 : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeaves t4 ∧
      (Inv s → EndsIn Inv t4) ∧ ∀ (w : Fin 2 × Fin 2 → ℂ) (ρ : M4), chanW t4 w ρ = ((startWeight w : ℝ) : ℂ) •
        Matrix.of fun p q => APFProc.Trees.act t (Matrix.of fun c c' => ρ (p.1, c) (q.1, c')) p.2 q.2 := by
  induction t with
  | done x =>
    intro s _
    refine ⟨.done s, done_product s, fun h _ => h, fun w ρ => ?_⟩
    rw [chanW_of_products (TreeM.done s) (fun _ => 1) (fun _ => 1)
      (fun _ => by show (1 : Matrix W4 W4 ℂ) = _; exact kron_one_one4.symm)]
    have e0 : ∑ _x : Fin (leafNM (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) s)),
        ((startWeight ((1 : M4) *ᵥ w) : ℝ) : ℂ) • ((1 : M4) * ρ * (1 : M4)ᴴ) =
        ((startWeight ((1 : M4) *ᵥ w) : ℝ) : ℂ) • ((1 : M4) * ρ * (1 : M4)ᴴ) := Fin.sum_univ_one _
    rw [e0, Matrix.one_mulVec, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    congr 1
  | step x b child ih =>
    intro s hs
    subst hs
    have hk : ∀ j : Fin (jsem4 sem meets s (Sum.inl ⟨1, φ (s 1) b⟩ : JAct4 A meets s)).n,
        ∃ t4 : TreeM (JAct4 A meets) (jsem4 sem meets) ((jsem4 sem meets s (Sum.inl ⟨1, φ (s 1) b⟩)).next j),
          ProductLeaves t4 ∧ (Inv ((jsem4 sem meets s (Sum.inl ⟨1, φ (s 1) b⟩)).next j) → EndsIn Inv t4) ∧
          ∀ (w : Fin 2 × Fin 2 → ℂ) (ρ : M4), chanW t4 w ρ = ((startWeight w : ℝ) : ℂ) •
            Matrix.of fun p q => APFProc.Trees.act (child j) (Matrix.of fun c c' => ρ (p.1, c) (q.1, c')) p.2 q.2 :=
      fun j => ih j (Function.update s 1 ((sem (s 1) (φ (s 1) b)).next j)) (Function.update_self _ _ _)
    choose k hkp hke hkc using hk
    refine ⟨.step s (.inl ⟨1, φ (s 1) b⟩) k, ?_, ?_, ?_⟩
    · intro l
      obtain ⟨j, l', hl⟩ := leaf_stepM (B := JAct4 A meets) (isem := jsem4 sem meets) s _ k l
      obtain ⟨A1, B1, h1⟩ := hkp j l'
      refine ⟨A1 * APFTarget.kron (1 : Matrix (Fin 2) (Fin 2) ℂ) ((sem (s 1) (φ (s 1) b)).K j), B1 * 1, ?_⟩
      rw [hl, h1]
      show _ * onWay4 1 _ = _
      rw [onWay4_one, kron_mulG]
    · intro hI l
      show Inv (leafEndM (k _) _)
      exact hke _ (hInv s b _ hI) _
    · intro w ρ
      have hstep := chanW_step (isem := jsem4 sem meets) (s := s) (Sum.inl ⟨1, φ (s 1) b⟩ : JAct4 A meets s) k
        (fun j => APFTarget.kron (1 : Matrix (Fin 2) (Fin 2) ℂ) ((sem (s 1) (φ (s 1) b)).K j))
        (fun j => by show onWay4 1 _ = _; rw [onWay4_one]) w ρ
      rw [hstep]
      simp only [hkc]
      rw [← Finset.smul_sum]
      congr 1
      ext p q
      simp only [Matrix.sum_apply, Matrix.of_apply, block_conj1]
      show _ = (∑ j, APFProc.Trees.act (child j) (ad ((sem (s 1) (φ (s 1) b)).K j)
        (Matrix.of fun c c' => ρ (p.1, c) (q.1, c')))) p.2 q.2
      rw [Matrix.sum_apply]
      rfl

end Lift

section Near

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J}

theorem sw_zero (v : Fin 2 × Fin 2 → ℂ) (hv : startWeight v = 0) : v = 0 := by
  funext p
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Complex.normSq_nonneg (v q))).mp hv p (Finset.mem_univ p)
  exact Complex.normSq_eq_zero.mp h

theorem entry_le_sw (v : Fin 2 × Fin 2 → ℂ) (p q : Fin 2 × Fin 2) : ‖v p * star (v q)‖ ≤ startWeight v := by
  have hp : Complex.normSq (v p) ≤ startWeight v :=
    Finset.single_le_sum (fun r _ => Complex.normSq_nonneg (v r)) (Finset.mem_univ p)
  have hq : Complex.normSq (v q) ≤ startWeight v :=
    Finset.single_le_sum (fun r _ => Complex.normSq_nonneg (v r)) (Finset.mem_univ q)
  rw [Complex.normSq_eq_norm_sq] at hp hq
  rw [norm_mul, norm_star]
  nlinarith [norm_nonneg (v p), norm_nonneg (v q), sq_nonneg (‖v p‖ - ‖v q‖)]

theorem chanW_zero {s : J} (t : TreeM Bt isem s) (w : Fin 2 × Fin 2 → ℂ) : chanW t w 0 = 0 := by
  unfold chanW
  simp

theorem near_scaled (Φ : M2' → M2') (hΦ : ∀ (r : ℂ) ρ, Φ (r • ρ) = r • Φ ρ) (V : M2') (δ c : ℝ) (hc : 0 < c)
    (hn : NearC δ Φ (ad V)) (B : M2') (hB : Small c B) (a a' : Fin 2) :
    ‖(Φ B - ad V B) a a'‖ ≤ 2 * (c * δ) := by
  have h1 : Small 1 (((c⁻¹ : ℝ) : ℂ) • B) := by
    have := small_smul c⁻¹ (inv_nonneg.mpr hc.le) hB
    rwa [inv_mul_cancel₀ hc.ne'] at this
  have h2 := hn _ h1
  have hadV : ∀ (r : ℂ) ρ, ad V (r • ρ) = r • ad V ρ := fun r ρ => by
    simp only [ad, Matrix.mul_smul, Matrix.smul_mul]
  have e : Φ B - ad V B = ((c : ℝ) : ℂ) • (Φ (((c⁻¹ : ℝ) : ℂ) • B) - ad V (((c⁻¹ : ℝ) : ℂ) • B)) := by
    rw [hΦ, hadV, ← smul_sub, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  rw [e]
  exact small_entries (small_smul c hc.le h2) a a'

theorem near_of_lift0 {s : J} (t4 : TreeM Bt isem s) (Φ : M2' → M2')
    (hc : ∀ (w : Fin 2 × Fin 2 → ℂ) (ρ : M4), chanW t4 w ρ = ((startWeight w : ℝ) : ℂ) •
      Matrix.of fun p q => Φ (Matrix.of fun c c' => ρ (c, p.2) (c', q.2)) p.1 q.1)
    (hΦ : ∀ (r : ℂ) ρ, Φ (r • ρ) = r • Φ ρ) (V : M2') (δ : ℝ) (hδ : 0 ≤ δ) (hn : NearC δ Φ (ad V)) :
    NearR (4 * δ) t4 (APFTarget.kron V 1) := by
  intro w v i j
  show ‖(chanW t4 w (vecMulVec v (star v)) - ((startWeight w : ℝ) : ℂ) • (APFTarget.kron V (1 : M2') *
    vecMulVec v (star v) * (APFTarget.kron V (1 : M2'))ᴴ) : M4) i j‖ ≤ 4 * δ * startWeight w * startWeight v
  by_cases hv : startWeight v = 0
  · have hz : vecMulVec v (star v) = 0 := by
      rw [sw_zero v hv]
      ext a b
      simp
    rw [hz, chanW_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, Matrix.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (sw_nonneg w)) (sw_nonneg v)
  have hvpos : 0 < startWeight v := lt_of_le_of_ne (sw_nonneg v) (Ne.symm hv)
  have hconj : APFTarget.kron V (1 : M2') * vecMulVec v (star v) * (APFTarget.kron V (1 : M2'))ᴴ =
      Matrix.of fun p q => ad V (Matrix.of fun c c' => (vecMulVec v (star v)) (c, p.2) (c', q.2)) p.1 q.1 := by
    ext p q
    exact congrFun (congrFun (block_conj0 V (vecMulVec v (star v)) p.2 q.2) p.1) q.1
  rw [hc, hconj, ← smul_sub, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sw_nonneg w)]
  simp only [Matrix.sub_apply, Matrix.of_apply]
  have hB : Small (2 * startWeight v) (Matrix.of fun c c' => (vecMulVec v (star v)) (c, i.2) (c', j.2)) :=
    APFOne.Core.small_of_entries _ _ (fun c c' => by
      simp only [Matrix.of_apply, vecMulVec_apply, Pi.star_apply]
      exact entry_le_sw v _ _)
  have h := near_scaled Φ hΦ V δ (2 * startWeight v) (by positivity) hn _ hB i.1 j.1
  rw [Matrix.sub_apply] at h
  calc startWeight w * ‖_‖ ≤ startWeight w * (2 * (2 * startWeight v * δ)) :=
        mul_le_mul_of_nonneg_left h (sw_nonneg w)
    _ = 4 * δ * startWeight w * startWeight v := by ring

theorem near_of_lift1 {s : J} (t4 : TreeM Bt isem s) (Φ : M2' → M2')
    (hc : ∀ (w : Fin 2 × Fin 2 → ℂ) (ρ : M4), chanW t4 w ρ = ((startWeight w : ℝ) : ℂ) •
      Matrix.of fun p q => Φ (Matrix.of fun c c' => ρ (p.1, c) (q.1, c')) p.2 q.2)
    (hΦ : ∀ (r : ℂ) ρ, Φ (r • ρ) = r • Φ ρ) (V : M2') (δ : ℝ) (hδ : 0 ≤ δ) (hn : NearC δ Φ (ad V)) :
    NearR (4 * δ) t4 (APFTarget.kron 1 V) := by
  intro w v i j
  show ‖(chanW t4 w (vecMulVec v (star v)) - ((startWeight w : ℝ) : ℂ) • (APFTarget.kron (1 : M2') V *
    vecMulVec v (star v) * (APFTarget.kron (1 : M2') V)ᴴ) : M4) i j‖ ≤ 4 * δ * startWeight w * startWeight v
  by_cases hv : startWeight v = 0
  · have hz : vecMulVec v (star v) = 0 := by
      rw [sw_zero v hv]
      ext a b
      simp
    rw [hz, chanW_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, Matrix.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (sw_nonneg w)) (sw_nonneg v)
  have hvpos : 0 < startWeight v := lt_of_le_of_ne (sw_nonneg v) (Ne.symm hv)
  have hconj : APFTarget.kron (1 : M2') V * vecMulVec v (star v) * (APFTarget.kron (1 : M2') V)ᴴ =
      Matrix.of fun p q => ad V (Matrix.of fun c c' => (vecMulVec v (star v)) (p.1, c) (q.1, c')) p.2 q.2 := by
    ext p q
    exact congrFun (congrFun (block_conj1 V (vecMulVec v (star v)) p.1 q.1) p.2) q.2
  rw [hc, hconj, ← smul_sub, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sw_nonneg w)]
  simp only [Matrix.sub_apply, Matrix.of_apply]
  have hB : Small (2 * startWeight v) (Matrix.of fun c c' => (vecMulVec v (star v)) (i.1, c) (j.1, c')) :=
    APFOne.Core.small_of_entries _ _ (fun c c' => by
      simp only [Matrix.of_apply, vecMulVec_apply, Pi.star_apply]
      exact entry_le_sw v _ _)
  have h := near_scaled Φ hΦ V δ (2 * startWeight v) (by positivity) hn _ hB i.2 j.2
  rw [Matrix.sub_apply] at h
  calc startWeight w * ‖_‖ ≤ startWeight w * (2 * (2 * startWeight v * δ)) :=
        mul_le_mul_of_nonneg_left h (sw_nonneg w)
    _ = 4 * δ * startWeight w * startWeight v := by ring

end Near

section Gates

variable {S : Type} {A : S → Type}

theorem gates_on_one_carrier (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {A' : S → Type}
    (φ : ∀ s, A' s → A s) (Inv : (Fin 4 → S) → Prop)
    (hInv0 : ∀ (s : Fin 4 → S) (b : A' (s 0)) (j : Fin (sem (s 0) (φ (s 0) b)).n), Inv s →
      Inv (Function.update s 0 ((sem (s 0) (φ (s 0) b)).next j)))
    (hInv1 : ∀ (s : Fin 4 → S) (b : A' (s 1)) (j : Fin (sem (s 1) (φ (s 1) b)).n), Inv s →
      Inv (Function.update s 1 ((sem (s 1) (φ (s 1) b)).next j)))
    (hnear : ∀ (x : S) (V : Matrix (Fin 2) (Fin 2) ℂ), Vᴴ * V = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ t : APFProc.Trees.PTree A' (fun s b => sem s (φ s b)) x, NearC ε (APFProc.Trees.act t) (ad V)) :
    (∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron V 1)) ∧
    (∀ V : Matrix (Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 → ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
        ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t (APFTarget.kron 1 V)) := by
  refine ⟨fun V hV δ hδ s hs => ?_, fun V hV δ hδ s hs => ?_⟩
  · obtain ⟨t, ht⟩ := hnear (s 0) V hV (δ / 4) (by positivity)
    obtain ⟨t4, hp, he, hc⟩ := lift0 sem meets φ Inv hInv0 t s rfl
    have h := near_of_lift0 t4 (APFProc.Trees.act t) hc (act_smul t) V (δ / 4) (by positivity) ht
    refine ⟨t4, hp, he hs, ?_⟩
    rwa [show 4 * (δ / 4) = δ by ring] at h
  · obtain ⟨t, ht⟩ := hnear (s 1) V hV (δ / 4) (by positivity)
    obtain ⟨t4, hp, he, hc⟩ := lift1 sem meets φ Inv hInv1 t s rfl
    have h := near_of_lift1 t4 (APFProc.Trees.act t) hc (act_smul t) V (δ / 4) (by positivity) ht
    refine ⟨t4, hp, he hs, ?_⟩
    rwa [show 4 * (δ / 4) = δ by ring] at h

end Gates

section TheOneWorld

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterWord APFOne.QuarterRaw
  APFOne.WorldProc

theorem gadget_shape_raw (s : Sit) (R : RawInst Sit) (hR : R = worldGadget s) :
    ∃ (w : Fin R.n → ℝ) (u : Fin R.n → ℂ) (j0 : Fin R.n),
      (∀ j, R.next j = s) ∧ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, ‖u j‖ = 1) ∧ 0 < w j0 ∧ w j0 < 1 ∧
      (∀ m : ℕ, 0 < m → u j0 ^ m ≠ 1) ∧
      ∀ j ρ, ad (R.K j) ρ = ((w j : ℝ) : ℂ) • ad (D (u j)) ρ := by
  subst hR
  rw [worldGadget_eq]
  obtain ⟨hA, hB, hAB, hfree⟩ := gadgetCoin_fit s.2.1 s.2.2
  obtain ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := gadget_turn_shape (gAxis s.2.1)
    (APFOne.TubeForm.tubeFormLinks (gAxis s.2.1)) s.2.2 (gadgetCoin s.2.1 s.2.2) (scale (gTotal s)) s hA hB hAB
    hfree (normSq_scale _ (gTotal_pos s))
  exact ⟨wt, u, j0, h1, h2, h3, h4, h5, h6, h7, fun j ρ => ad_of_sandwich _ _ _ (h8 j) ρ⟩

theorem quarter_shape_raw (s : Sit) (R : RawInst Sit) (hR : R = quarterRaw s) :
    ∃ (m m' : ℕ) (e : Fin R.n ≃ Fin m ⊕ Fin m') (Q : M2)
      (wS : Fin m → ℝ) (α β : Fin m → ℂ) (wM : Fin m' → ℝ) (γ : Fin m' → ℂ) (P : Fin m' → M2),
      Qᴴ * Q = 1 ∧ Complex.normSq (Q 0 0) = 1 / 2 ∧ Complex.normSq (Q 0 1) = 1 / 2 ∧
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wM i) ∧ 2 / 3 ≤ ∑ i, wS i ∧ ∑ i, wS i + ∑ i, wM i = 1 ∧
      (∀ i, ‖α i‖ = 1) ∧ (∀ i, β i = 1 ∨ β i = -1) ∧ (∀ i, ‖γ i‖ = 1) ∧
      (∀ i, P i = D (γ i) ∨ P i = swapSides * D (γ i)) ∧
      (∀ i ρ, ad (R.K (e.symm (Sum.inl i))) ρ = ((wS i : ℝ) : ℂ) • ad (D (α i) * Q * D (β i)) ρ) ∧
      (∀ i ρ, ad (R.K (e.symm (Sum.inr i))) ρ = ((wM i : ℝ) : ℂ) • ad (P i) ρ) := by
  subst hR
  exact quarterRaw_chan_shape s

theorem quarter_parity_raw (s : Sit) (R : RawInst Sit) (hR : R = quarterRaw s) (j : Fin R.n) :
    APFOne.Parity.par (R.next j).2.2 = APFOne.Parity.par s.2.2 := by
  subst hR
  show APFOne.Parity.par (quarterNext s j).2.2 = APFOne.Parity.par s.2.2
  unfold quarterNext
  split_ifs with h
  · rw [APFOne.ParityThm.par_vadd, APFOne.ParityThm.qw_success_even _ _ h, add_zero]
  · rfl

theorem the_gadget_and_quarter_word_alone_come_near_every_unitary (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (x : Sit) (V : M2) (hV : Vᴴ * V = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : APFProc.Trees.PTree (fun _ => Bool) (fun s b => sem s (bif b then 2 else 0)) x,
      NearC ε (APFProc.Trees.act t) (ad V) := by
  refine APFProc.Trees.every_unitary_is_approached_by_a_process_tree (2 / 3) (by norm_num) (fun s => ?_)
    (fun s => ?_) x V hV ε hε
  · obtain ⟨w, u, j0, hh⟩ := gadget_shape_raw s _ (h0 s)
    exact ⟨false, w, u, j0, hh⟩
  · obtain ⟨m, m', e, Q, wS, α, β, wM, γ, P, hh⟩ := quarter_shape_raw s _ (h2 s)
    exact ⟨true, m, m', e, Q, wS, α, β, wM, γ, P, hh⟩

theorem restricted_keeps_parity (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (s : Sit) (b : Bool) (j : Fin (sem s (bif b then 2 else 0)).n) :
    APFOne.Parity.par ((sem s (bif b then 2 else 0)).next j).2.2 = APFOne.Parity.par s.2.2 := by
  cases b
  · obtain ⟨_, _, _, hn, _⟩ := gadget_shape_raw s _ (h0 s)
    have e : (sem s 0).next j = s := hn j
    show APFOne.Parity.par ((sem s 0).next j).2.2 = _
    rw [e]
  · exact quarter_parity_raw s _ (h2 s) j

theorem for_the_one_world_given_trees_near_CZ_the_joint_fragment_meets_KProcessUnitary_on_rank_four :
    ∃ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) ∧
      ∀ meets : Sit → Sit → Bool,
      (∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 →
        ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s, ProductLeaves t ∧
          EndsIn (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2) t ∧
          NearR δ t czM) →
      ∀ s0 : Fin 4 → Sit, APFOne.Parity.par (s0 0).2.2 = APFOne.Parity.par (s0 1).2.2 →
        ∃ R : APFTarget.SoundRep (APFSib.JointFrag.jointFragment sem meets s0), R.n = 4 ∧
          APFTarget.ProcessRep R (APFSib.JointFrag.jointProcs sem meets s0) ∧
          (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
            ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
          APFTarget.KProcessUnitary R (APFSib.JointFrag.jointProcs sem meets s0) := by
  obtain ⟨sem, h0, h1, h2, h3, -, -⟩ :=
    the_one_worlds_four_instruments_meet_the_closure_reading_and_their_process_trees_come_near_every_unitary
  refine ⟨sem, h0, h1, h2, h3, fun meets hcz s0 hs0 => ?_⟩
  have hG := APFOne.FrameThm.world_hG sem h0 h1 h2 h3
  obtain ⟨hl, hr⟩ := gates_on_one_carrier sem meets (fun _ b => bif b then (2 : Fin 4) else 0)
    (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2)
    (fun s b j hs => by
      show APFOne.Parity.par ((Function.update s 0 _) 0).2.2 = APFOne.Parity.par ((Function.update s 0 _) 1).2.2
      rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        restricted_keeps_parity sem h0 h2 (s 0) b j]
      exact hs)
    (fun s b j hs => by
      show APFOne.Parity.par ((Function.update s 1 _) 0).2.2 = APFOne.Parity.par ((Function.update s 1 _) 1).2.2
      rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
        restricted_keeps_parity sem h0 h2 (s 1) b j]
      exact hs)
    (fun x V hV ε hε => the_gadget_and_quarter_word_alone_come_near_every_unitary sem h0 h2 x V hV ε hε)
  exact APFOne.JointUnitaryThm.the_joint_fragment_meets_process_saturation sem meets hG _ hl hr hcz s0 hs0

end TheOneWorld

end APFOne.LiftThm
