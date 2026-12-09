/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 325, 2026-12-01; not gated, not reviewed)
name: APFOne_trees_of_the_gadget_and_quarter_word_lifted_to_the_register_come_near_its_every_turn_from_every_start_of_helper_3_with_leaves_on_the_three_held_beside_helper_3
title: Trees of the clean gadget and the quarter word, lifted to the register, come near its every turn from every
 start of helper 3, with leaves on the three held beside helper 3
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-01 08:44 Pacific: "Proceed". Sib's scoping NOTE of 2026-11-30 21:11,
 item 5 ("one-number turns on the register"), this seat's; this seat's MSG_339, section 5. Pass 313 (row 197: act_smul,
 near_scaled, the_gadget_and_quarter_word_alone_come_near_every_unitary, restricted_keeps_parity), whose lifts to a
 carrier are carried here to helper 2. Pass 324 (row 232: kronS, chanS, ProductLeavesS, NearS, split3 and their
 lemmas). Sib's resource world (leaf_stepM, kron_mulG, kron_ctG, kron_one_oneG, sum_fin_sigma) and Small,
 small_of_entries.
status: PROVED, from the files named.
statement: in words. Helper 2 is the register; the three held are the two carriers and the register; helper 3 is
 the helper.
 1. (onWay4_two_split, kron_reg_unitary) A map K on the register is 1 on the carriers beside K, on the three held,
    beside 1 on helper 3; for V unitary that map on the three held is unitary.
 2. (chanS_step, chanS_zero) For any split, a step whose branch maps are A ⊗ 1 acts on the held as its branches'
    trees, each after A ρ Aᴴ, from the same start of the helpers.
 3. (block_conj_reg) Conjugating by K on the register conjugates each block of the carriers by K.
 4. (lift2) A process tree of one way's instruments, restricted to a family of acts, run on the register: a tree
    with leaves on the three held beside helper 3, ending where Inv holds if each such step keeps Inv, whose channel
    on the three held from every start w of helper 3 is |w|² times the one-way tree's channel on the register's
    blocks.
 5. (wt_zero, entry_le_wt, near_of_lift2) If the one-way channel is δ-near V's, the lifted tree is 4δ-near the turn
    V on the register, on rank-one inputs from every start of helper 3.
 6. (gates_on_the_register) So restricted trees near every unitary at every situation, whose steps keep Inv, give
    for every unitary V and δ > 0, from every situation where Inv holds, such a tree δ-near V on the register.
 7. (for_the_one_world_every_turn_of_the_register_is_approached) For every sem whose instruments 0 and 2 are the one
    world's clean gadget and quarter word, every rule of meeting, and every Inv kept when the register moves to a
    place of the same parity: the same, with trees of the clean gadget and the quarter word alone.
note: It is item 5 of Sib's scoping table: the register's turns as gates for row 232. The trees leave out the
 x-reading, which flips a place's parity, as row 197's do. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFOne_for_any_split_of_the_four_numbers_trees_near_each_gate_with_product_leaves_chain_and_for_three_held_and_one_helper_every_product_of_gates_is_approached_on_rank_eight
import Theorems.Thm_APFOne_trees_of_the_gadget_and_quarter_word_lifted_to_a_carrier_give_the_one_carrier_gates_so_for_the_one_world_only_the_CZ_gate_is_left_for_KProcessUnitary_on_rank_four

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.ResRetry APFOne.Chain APFOne.Split
  APFSib.Fragment APFProc.Channels APFSib.Steering

namespace APFOne.RegisterThm
open APFSib.ResWorldThm APFSib.ResRetryThm APFOne.ChainThm APFOne.SplitThm APFOne.LiftThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

theorem onWay4_two_split (K : M2') : onWay4 2 K = kronS split3 (APFTarget.kron (1 : M4) K) 1 := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
  have e : (∀ k : Fin 4, k ≠ 2 → side4 k ((a, b), (c, d)) = side4 k ((a', b'), (c', d'))) ↔
      (a = a' ∧ b = b') ∧ d = d' := by
    constructor
    · intro h
      exact ⟨⟨h 0 (by decide), h 1 (by decide)⟩, h 3 (by decide)⟩
    · rintro ⟨⟨h0, h1⟩, h3⟩ k hk
      fin_cases k <;> simp_all [side4]
  simp only [onWay4, kronS, split3, Equiv.coe_fn_mk, Matrix.of_apply, APFTarget.kron, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases h : (a = a' ∧ b = b') ∧ d = d'
  · rw [if_pos (e.mpr h)]
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp [side4]
  · rw [if_neg (fun h' => h (e.mp h'))]
    by_cases h1 : a = a' ∧ b = b'
    · have h2 : ¬ d = d' := fun h2 => h ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

theorem kron_reg_unitary (V : M2') (hV : Vᴴ * V = 1) :
    (APFTarget.kron (1 : M4) V)ᴴ * APFTarget.kron (1 : M4) V = 1 := by
  rw [kron_ctG, kron_mulG, Matrix.conjTranspose_one, Matrix.one_mul, hV, kron_one_oneG]

section Generic

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J}

theorem chanS_step {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    {s : J} (b : Bt s) (child : (j : Fin (isem s b).n) → TreeM Bt isem ((isem s b).next j))
    (Am : Fin (isem s b).n → Matrix X X ℂ) (hK : ∀ j, (isem s b).K j = kronS σ (Am j) 1)
    (w : Y → ℂ) (ρ : Matrix X X ℂ) :
    chanS σ (TreeM.step s b child) w ρ = ∑ j, chanS σ (child j) w (Am j * ρ * (Am j)ᴴ) := by
  unfold chanS
  rw [Fintype.sum_prod_type]
  show ∑ l : Fin (∑ j, leafNM (child j)), _ = _
  rw [APFSib.ResRetryThm.sum_fin_sigma]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun l' _ => Finset.sum_congr rfl (fun h _ => ?_))
  have e1 : leafKM (TreeM.step s b child) (finSigmaFinEquiv ⟨j, l'⟩) = leafKM (child j) l' * (isem s b).K j := by
    simp only [leafKM]
    rw [Equiv.symm_apply_apply]
  have e2 : readOutS σ h * leafKM (TreeM.step s b child) (finSigmaFinEquiv ⟨j, l'⟩) * resInS σ w =
      readOutS σ h * leafKM (child j) l' * resInS σ w * Am j := by
    rw [e1, hK, Matrix.mul_assoc (readOutS σ h), Matrix.mul_assoc, kronS_resIn, Matrix.one_mulVec]
    simp only [Matrix.mul_assoc]
  rw [e2, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem chanS_zero {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (σ : W4 ≃ X × Y)
    {s : J} (t : TreeM Bt isem s) (w : Y → ℂ) : chanS σ t w 0 = 0 := by
  unfold chanS
  simp

end Generic

theorem block_conj_reg (K : M2') (ρ : Matrix W8 W8 ℂ) (a a' : Fin 2 × Fin 2) :
    (Matrix.of fun c c' => (APFTarget.kron (1 : M4) K * ρ * (APFTarget.kron (1 : M4) K)ᴴ) (a, c) (a', c')) =
      ad K (Matrix.of fun c c' => ρ (a, c) (a', c')) := by
  ext c c'
  obtain ⟨a1, a2⟩ := a'
  fin_cases a1 <;> fin_cases a2 <;> simp [ad, Matrix.mul_apply, Fintype.sum_prod_type, APFTarget.kron, Matrix.one_apply]

section Lift

variable {S : Type} {A : S → Type}

theorem lift2 (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {A' : S → Type} (φ : ∀ s, A' s → A s)
    (Inv : (Fin 4 → S) → Prop)
    (hInv : ∀ (s : Fin 4 → S) (b : A' (s 2)) (j : Fin (sem (s 2) (φ (s 2) b)).n), Inv s →
      Inv (Function.update s 2 ((sem (s 2) (φ (s 2) b)).next j))) {x : S}
    (t : APFProc.Trees.PTree A' (fun s b => sem s (φ s b)) x) :
    ∀ s : Fin 4 → S, s 2 = x → ∃ t4 : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeavesS split3 t4 ∧
      (Inv s → EndsIn Inv t4) ∧ ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ), chanS split3 t4 w ρ = ((wtF w : ℝ) : ℂ) •
        Matrix.of fun p q => APFProc.Trees.act t (Matrix.of fun c c' => ρ (p.1, c) (q.1, c')) p.2 q.2 := by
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
    have hk : ∀ j : Fin (jsem4 sem meets s (Sum.inl ⟨2, φ (s 2) b⟩ : JAct4 A meets s)).n,
        ∃ t4 : TreeM (JAct4 A meets) (jsem4 sem meets) ((jsem4 sem meets s (Sum.inl ⟨2, φ (s 2) b⟩)).next j),
          ProductLeavesS split3 t4 ∧ (Inv ((jsem4 sem meets s (Sum.inl ⟨2, φ (s 2) b⟩)).next j) → EndsIn Inv t4) ∧
          ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ), chanS split3 t4 w ρ = ((wtF w : ℝ) : ℂ) •
            Matrix.of fun p q => APFProc.Trees.act (child j) (Matrix.of fun c c' => ρ (p.1, c) (q.1, c')) p.2 q.2 :=
      fun j => ih j (Function.update s 2 ((sem (s 2) (φ (s 2) b)).next j)) (Function.update_self _ _ _)
    choose k hkp hke hkc using hk
    refine ⟨.step s (.inl ⟨2, φ (s 2) b⟩) k, ?_, ?_, ?_⟩
    · intro l
      obtain ⟨j, l', hl⟩ := leaf_stepM (B := JAct4 A meets) (isem := jsem4 sem meets) s _ k l
      obtain ⟨A1, B1, h1⟩ := hkp j l'
      refine ⟨A1 * APFTarget.kron (1 : M4) ((sem (s 2) (φ (s 2) b)).K j), B1 * 1, ?_⟩
      rw [hl, h1]
      show _ * onWay4 2 _ = _
      rw [onWay4_two_split, kronS_mul]
    · intro hI l
      show Inv (leafEndM (k _) _)
      exact hke _ (hInv s b _ hI) _
    · intro w ρ
      have hstep := chanS_step (isem := jsem4 sem meets) (s := s) split3
        (Sum.inl ⟨2, φ (s 2) b⟩ : JAct4 A meets s) k
        (fun j => APFTarget.kron (1 : M4) ((sem (s 2) (φ (s 2) b)).K j))
        (fun j => by show onWay4 2 _ = _; rw [onWay4_two_split]) w ρ
      rw [hstep]
      simp only [hkc]
      rw [← Finset.smul_sum]
      congr 1
      ext p q
      simp only [Matrix.sum_apply, Matrix.of_apply, block_conj_reg]
      show _ = (∑ j, APFProc.Trees.act (child j) (ad ((sem (s 2) (φ (s 2) b)).K j)
        (Matrix.of fun c c' => ρ (p.1, c) (q.1, c')))) p.2 q.2
      rw [Matrix.sum_apply]
      rfl

end Lift

section Near

variable {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J}

theorem wt_zero (v : W8 → ℂ) (hv : wtF v = 0) : v = 0 := by
  funext p
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Complex.normSq_nonneg (v q))).mp hv p (Finset.mem_univ p)
  exact Complex.normSq_eq_zero.mp h

theorem entry_le_wt (v : W8 → ℂ) (p q : W8) : ‖v p * star (v q)‖ ≤ wtF v := by
  have hp : Complex.normSq (v p) ≤ wtF v :=
    Finset.single_le_sum (fun r _ => Complex.normSq_nonneg (v r)) (Finset.mem_univ p)
  have hq : Complex.normSq (v q) ≤ wtF v :=
    Finset.single_le_sum (fun r _ => Complex.normSq_nonneg (v r)) (Finset.mem_univ q)
  rw [Complex.normSq_eq_norm_sq] at hp hq
  rw [norm_mul, norm_star]
  nlinarith [norm_nonneg (v p), norm_nonneg (v q), sq_nonneg (‖v p‖ - ‖v q‖)]

theorem near_of_lift2 {s : J} (t4 : TreeM Bt isem s) (Φ : M2' → M2')
    (hc : ∀ (w : Fin 2 → ℂ) (ρ : Matrix W8 W8 ℂ), chanS split3 t4 w ρ = ((wtF w : ℝ) : ℂ) •
      Matrix.of fun p q => Φ (Matrix.of fun c c' => ρ (p.1, c) (q.1, c')) p.2 q.2)
    (hΦ : ∀ (r : ℂ) ρ, Φ (r • ρ) = r • Φ ρ) (V : M2') (δ : ℝ) (hδ : 0 ≤ δ) (hn : NearC δ Φ (ad V)) :
    NearS split3 (4 * δ) t4 (APFTarget.kron (1 : M4) V) := by
  intro w v i j
  show ‖(chanS split3 t4 w (vecMulVec v (star v)) - ((wtF w : ℝ) : ℂ) • (APFTarget.kron (1 : M4) V *
    vecMulVec v (star v) * (APFTarget.kron (1 : M4) V)ᴴ) : Matrix W8 W8 ℂ) i j‖ ≤ 4 * δ * wtF w * wtF v
  by_cases hv : wtF v = 0
  · have hz : vecMulVec v (star v) = 0 := by
      rw [wt_zero v hv]
      ext a b
      simp
    rw [hz, chanS_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, Matrix.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (wt_nonneg w)) (wt_nonneg v)
  have hconj : APFTarget.kron (1 : M4) V * vecMulVec v (star v) * (APFTarget.kron (1 : M4) V)ᴴ =
      Matrix.of fun p q => ad V (Matrix.of fun c c' => (vecMulVec v (star v)) (p.1, c) (q.1, c')) p.2 q.2 := by
    ext p q
    exact congrFun (congrFun (block_conj_reg V (vecMulVec v (star v)) p.1 q.1) p.2) q.2
  rw [hc, hconj, ← smul_sub, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wt_nonneg w)]
  simp only [Matrix.sub_apply, Matrix.of_apply]
  have hB : Small (2 * wtF v) (Matrix.of fun c c' => (vecMulVec v (star v)) (i.1, c) (j.1, c')) :=
    APFOne.Core.small_of_entries _ _ (fun c c' => by
      simp only [Matrix.of_apply, vecMulVec_apply, Pi.star_apply]
      exact entry_le_wt v _ _)
  have h := near_scaled Φ hΦ V δ (2 * wtF v) (by have := wt_nonneg v; positivity) hn _ hB i.2 j.2
  rw [Matrix.sub_apply] at h
  calc wtF w * ‖_‖ ≤ wtF w * (2 * (2 * wtF v * δ)) :=
        mul_le_mul_of_nonneg_left h (wt_nonneg w)
    _ = 4 * δ * wtF w * wtF v := by ring

end Near

section Gates

variable {S : Type} {A : S → Type}

/-- **Item 5, for any instruments.** Restricted one-way trees near every unitary, whose steps on number 2 keep Inv,
give, for every unitary V, trees near V on the register (helper 2), from every start of helper 3, with leaves a map
on the three held beside a map on helper 3, ending where Inv holds. -/
theorem gates_on_the_register (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) {A' : S → Type}
    (φ : ∀ s, A' s → A s) (Inv : (Fin 4 → S) → Prop)
    (hInv2 : ∀ (s : Fin 4 → S) (b : A' (s 2)) (j : Fin (sem (s 2) (φ (s 2) b)).n), Inv s →
      Inv (Function.update s 2 ((sem (s 2) (φ (s 2) b)).next j)))
    (hnear : ∀ (x : S) (V : Matrix (Fin 2) (Fin 2) ℂ), Vᴴ * V = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ t : APFProc.Trees.PTree A' (fun s b => sem s (φ s b)) x, NearC ε (APFProc.Trees.act t) (ad V))
    (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : Vᴴ * V = 1) (δ : ℝ) (hδ : 0 < δ) (s : Fin 4 → S) (hs : Inv s) :
    ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s,
      ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t (APFTarget.kron (1 : M4) V) := by
  obtain ⟨t, ht⟩ := hnear (s 2) V hV (δ / 4) (by positivity)
  obtain ⟨t4, hp, he, hc⟩ := lift2 sem meets φ Inv hInv2 t s rfl
  have h := near_of_lift2 t4 (APFProc.Trees.act t) hc (act_smul t) V (δ / 4) (by positivity) ht
  refine ⟨t4, hp, he hs, ?_⟩
  rwa [show 4 * (δ / 4) = δ by ring] at h

end Gates

section TheOneWorld

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

/-- **Item 5, for the one world.** For every sem whose instruments 0 and 2 are the one world's clean gadget and
quarter word, every rule of meeting, and every condition Inv on situations that is kept when the register moves to a
place of the same parity: every unitary V on the register has trees from every situation where Inv holds, near V
from every start of helper 3, with leaves a map on the three held beside a map on helper 3, ending where Inv
holds. -/
theorem for_the_one_world_every_turn_of_the_register_is_approached (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (Inv : (Fin 4 → Sit) → Prop)
    (hInv : ∀ (s : Fin 4 → Sit) (y : Sit), APFOne.Parity.par y.2.2 = APFOne.Parity.par (s 2).2.2 → Inv s →
      Inv (Function.update s 2 y))
    (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : Vᴴ * V = 1) (δ : ℝ) (hδ : 0 < δ) (s : Fin 4 → Sit) (hs : Inv s) :
    ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s,
      ProductLeavesS split3 t ∧ EndsIn Inv t ∧ NearS split3 δ t (APFTarget.kron (1 : M4) V) :=
  gates_on_the_register sem meets (fun _ b => bif b then (2 : Fin 4) else 0) Inv
    (fun s b j hs => hInv s _ (restricted_keeps_parity sem h0 h2 (s 2) b j) hs)
    (fun x V hV ε hε => the_gadget_and_quarter_word_alone_come_near_every_unitary sem h0 h2 x V hV ε hε)
    V hV δ hδ s hs

end TheOneWorld

end APFOne.RegisterThm
