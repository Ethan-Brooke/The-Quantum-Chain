/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_tries_whose_prep_tells_the_phases_need_their_chance_only_where_the_carriers_share_a_parity_and_for_the_one_world_the_x_reading_gives_the_readings
title: Tries whose prep tells the phases need their chance only where the carriers share a parity; and for the one
 world, with the x-reading giving the readings, only such a prep is left for KProcessUnitary on the joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 14:18 Pacific: "proceed". This seat's row 198 (APFSib.PhaseTryThm), whose chance
 hypothesis asks for a chance q at every start of the four numbers, also where the carriers' places have opposite
 parities. There the helpers, entangled by a meeting at one place, cannot end at the two carriers' places, since only
 the x-reading changes a place's parity and its branches have rank one; so that hypothesis cannot be met in the one
 world. The builder's pass 314 (APFOne.ReadAxisThm): the x-reading's branches at every situation.
status: THEOREMS. Items 1 and 2 on any world and any rule of meeting; item 3 for the one world.
statement:
 1. retry_near_HI: row 198's retry_near_H with the chance asked only where the condition holds.
 2. the_retries_whose_prep_has_its_chance_where_the_condition_holds_are_the_chainings_CZ_gate: the chaining's hcz
    from such tries, with the chance asked only where the condition holds.
 3. for_the_one_world_given_a_prep_with_its_chance_where_the_carriers_share_a_parity_the_joint_fragment_meets_
    KProcessUnitary_on_rank_four: for row 173's sem and any rule of meeting, with the x-reading as the reading act
    (the builder's pass 314 giving its form and unit axes), given a prep that tells the phases, with its
    decomposition, its resets to flat resources with unit phases where it says so, a chance q above nought from
    every start where the carriers share a parity, and its keeping that: at every s0 whose carriers share a parity,
    the joint fragment has a SoundRep of rank four with ProcessRep, the state clause and KProcessUnitary.
note: The proofs of 1 and 2 are row 198's, the chance used only at starts where the condition holds. What is left for
 the one world is the prep itself, with its chance from every start where the carriers share a parity. The NOTE of
 this pass says why that chance needs the helpers' walks to come home with a chance bounded below from every
 distance. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_tries_whose_prep_tells_the_flat_resources_phases_are_the_chainings_CZ_gate_and_for_the_one_world_given_such_a_prep_the_joint_fragment_meets_KProcessUnitary
import Theorems.Thm_APFOne_each_branch_of_the_x_reading_is_a_multiple_of_a_row_on_a_unit_axis_so_for_the_one_world_only_prep_is_left_for_KProcessUnitary_on_the_joint

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.ResRetry APFSib.ResRetryThm APFOne.Chain APFSib.PhaseTry APFSib.NearCorrThm APFSib.PhaseTryThm

namespace APFSib.PhaseTryInvThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section Try

variable {S : Type} {A : S → Type}

/-- **N tries whose prep tells the phases, the chance asked only where the condition holds.** Row 198's
`retry_near_H` with prep's chance q asked only at starts where the condition on the carriers holds: from every
situation where the condition holds and every start w of the helpers, on every v vᴴ, each entry of the carriers'
channel of N tries differs from |w|² · CZ v vᴴ CZᴴ by at most (2 (1 - q)^N + δ') |w|² |v|². -/
theorem retry_near_HI (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prepC : (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) →
      ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corrH : (Fin 2 → ℂ) → (Fin 2 → ℂ) → Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s,
      TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hax : ∀ x, ‖axis x‖ = 1)
    (Inv : (Fin 4 → S) → Prop) (hInv : ∀ s s' : Fin 4 → S, s 0 = s' 0 → s 1 = s' 1 → Inv s → Inv s')
    (δ' : ℝ) (hδ' : 0 ≤ δ')
    (hN : ∀ (h1 h2 : Fin 2 → ℂ), (∀ x, ‖h1 x‖ = 1) → (∀ y, ‖h2 y‖ = 1) → ∀ s1 s2 m1 m2 v1 v2 s,
      ‖v1‖ = 1 → ‖v2‖ = 1 → Inv s → NearR δ' (corrH h1 h2 s1 s2 m1 m2 v1 v2 s)
        (APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 h1 x))
          (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 h2 y))))
    (nP : (Fin 4 → S) → ℕ) (tagP : ∀ s, Fin (nP s) → Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
    (endP : ∀ s, Fin (nP s) → (Fin 4 → S)) (KP : ∀ s, Fin (nP s) → M4)
    (hsum : ∀ (k : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
      (s : Fin 4 → S) (Φ : Matrix W4 W4 ℂ → M4),
      ∑ l, Φ (leafKM (prepC k s) l) =
        ∑ p, ∑ l' : Fin (leafNM (k (tagP s p) (endP s p))),
          Φ (leafKM (k (tagP s p) (endP s p)) l' * APFTarget.kron (1 : M4) (KP s p)))
    (hsucc : ∀ s p h, tagP s p = some h → (∀ x, ‖h.1 x‖ = 1) ∧ (∀ y, ‖h.2 y‖ = 1) ∧
      ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, KP s p *ᵥ v = c • flatRes h.1 h.2)
    (q : ℝ) (hq1 : q ≤ 1)
    (hq : ∀ s, Inv s → ∀ (v : Fin 2 × Fin 2 → ℂ), ∑ p, (if (tagP s p).isSome = true ∧
        meets (endP s p 0) (endP s p 2) = true ∧ meets (endP s p 1) (endP s p 3) = true then 0
      else startWeight (KP s p *ᵥ v)) ≤ (1 - q) * startWeight v)
    (hInvP : ∀ s, Inv s → ∀ p, Inv (endP s p)) :
    ∀ (N : ℕ) (s : Fin 4 → S), Inv s → ∀ (w v : Fin 2 × Fin 2 → ℂ) (i k : Fin 2 × Fin 2),
      ‖(chanW (retryTreeH sem meets prepC rd rdSide axis corrH N s) w (vecMulVec v (star v)) -
        ((startWeight w : ℝ) : ℂ) • (czM * vecMulVec v (star v) * czMᴴ)) i k‖ ≤
        (2 * (1 - q) ^ N + δ') * startWeight w * startWeight v := by
  have hE : ∀ (v : Fin 2 × Fin 2 → ℂ) (i k : Fin 2 × Fin 2),
      ‖(vecMulVec v (star v) - czM * vecMulVec v (star v) * czMᴴ) i k‖ ≤ 2 * startWeight v := by
    intro v i k
    rw [Matrix.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [APFSib.CZGateThm.cz_conj_entry]
    have : ‖vecMulVec v (star v) i k‖ = ‖v i‖ * ‖v k‖ := by
      rw [vecMulVec_apply, norm_mul, Pi.star_apply, norm_star]
    rw [this]
    linarith [APFSib.CZGateThm.entry_le_weight v i k]
  have h1q : 0 ≤ 1 - q := by linarith
  intro N
  induction N with
  | zero =>
    intro s _ w v i k
    show ‖(chanW (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) s) w (vecMulVec v (star v)) -
      ((startWeight w : ℝ) : ℂ) • (czM * vecMulVec v (star v) * czMᴴ)) i k‖ ≤ _
    rw [chanW_done, ← smul_sub, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (APFOne.ChainThm.sw_nonneg w)]
    have hw0 := APFOne.ChainThm.sw_nonneg w
    have hv0 := APFOne.ChainThm.sw_nonneg v
    calc startWeight w * ‖(vecMulVec v (star v) - czM * vecMulVec v (star v) * czMᴴ) i k‖ ≤
        startWeight w * (2 * startWeight v) := mul_le_mul_of_nonneg_left (hE v i k) hw0
      _ ≤ (2 * (1 - q) ^ 0 + δ') * startWeight w * startWeight v := by
        rw [pow_zero]; nlinarith [mul_nonneg hw0 hv0, mul_nonneg hδ' (mul_nonneg hw0 hv0)]
  | succ N ih =>
    intro s hs w v i k
    have kb : ∀ (o : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ))) (s1 : Fin 4 → S) (u : Fin 2 × Fin 2 → ℂ), Inv s1 →
        (∀ h, o = some h → (∀ x, ‖h.1 x‖ = 1) ∧ (∀ y, ‖h.2 y‖ = 1) ∧ ∃ c : ℂ, u = c • flatRes h.1 h.2) →
        ‖(chanW (Option.elim o (retryTreeH sem meets prepC rd rdSide axis corrH N s1) (fun h =>
          if hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
            succTree sem meets rd rdSide axis (corrH h.1 h.2) s1 hc
          else retryTreeH sem meets prepC rd rdSide axis corrH N s1)) u (vecMulVec v (star v)) -
          ((startWeight u : ℝ) : ℂ) • (czM * vecMulVec v (star v) * czMᴴ)) i k‖ ≤
        δ' * startWeight u * startWeight v + 2 * (1 - q) ^ N * (if o.isSome = true ∧
          meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then 0 else startWeight u) * startWeight v := by
      intro o s1 u hs1 ho
      cases o with
      | none =>
        have := ih s1 hs1 u v i k
        simp only [Option.elim, Option.isSome_none, Bool.false_eq_true, false_and, if_false]
        linarith
      | some h =>
        simp only [Option.elim, Option.isSome_some, true_and]
        by_cases hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true
        · rw [dif_pos hc, if_pos hc]
          obtain ⟨hh1, hh2, c, hcu⟩ := ho h rfl
          rw [hcu]
          have := succ_near_H sem meets rd rdSide axis (corrH h.1 h.2) h.1 h.2 hh1 hh2 hrd hax Inv hInv δ'
            (hN h.1 h.2 hh1 hh2) s1 hc hs1 c v i k
          linarith
        · rw [dif_neg hc, if_neg hc]
          have := ih s1 hs1 u v i k
          linarith
    show ‖(chanW (prepC (fun o s1 => Option.elim o (retryTreeH sem meets prepC rd rdSide axis corrH N s1) (fun h =>
      if hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
        succTree sem meets rd rdSide axis (corrH h.1 h.2) s1 hc
      else retryTreeH sem meets prepC rd rdSide axis corrH N s1)) s) w (vecMulVec v (star v)) -
        ((startWeight w : ℝ) : ℂ) • (czM * vecMulVec v (star v) * czMᴴ)) i k‖ ≤ _
    rw [chanW_prepC sem meets prepC nP tagP endP KP hsum]
    have htw := total_prepC sem meets prepC nP tagP endP KP hsum s w
    rw [← htw, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    have hb := fun p => kb (tagP s p) (endP s p) (KP s p *ᵥ w) (hInvP s hs p) (fun h hh => by
      obtain ⟨hh1, hh2, hv⟩ := hsucc s p h hh
      obtain ⟨c, hc⟩ := hv w
      exact ⟨hh1, hh2, c, hc⟩)
    refine (Finset.sum_le_sum (fun p _ => hb p)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, htw]
    have hv0 := APFOne.ChainThm.sw_nonneg v
    have hpow : 0 ≤ 2 * (1 - q) ^ N := by positivity
    calc δ' * startWeight w * startWeight v + 2 * (1 - q) ^ N * (∑ p, (if (tagP s p).isSome = true ∧
          meets (endP s p 0) (endP s p 2) = true ∧ meets (endP s p 1) (endP s p 3) = true then 0
            else startWeight (KP s p *ᵥ w))) * startWeight v ≤
        δ' * startWeight w * startWeight v + 2 * (1 - q) ^ N * ((1 - q) * startWeight w) * startWeight v := by
          gcongr; exact hq s hs w
      _ = (2 * (1 - q) ^ (N + 1) + δ') * startWeight w * startWeight v := by ring


end Try

section Gate

variable {S : Type} {A : S → Type}

/-- **The CZ gate from tries whose prep has its chance where the condition holds.** Row 198's gate theorem with
prep's chance q asked only at starts where the condition on the carriers holds. For every δ above nought and every
situation where the condition holds, some number of tries is a tree with product leaves, ending where the condition
holds, NearR δ to CZ: the chaining's hcz. -/
theorem the_retries_whose_prep_has_its_chance_where_the_condition_holds_are_the_chainings_CZ_gate (sem : ∀ s, A s → Inst S)
    (meets : S → S → Bool)
    (prepC : (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) →
      ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hax : ∀ x, ‖axis x‖ = 1)
    (Inv : (Fin 4 → S) → Prop) (hInv : ∀ s s' : Fin 4 → S, s 0 = s' 0 → s 1 = s' 1 → Inv s → Inv s')
    (nP : (Fin 4 → S) → ℕ) (tagP : ∀ s, Fin (nP s) → Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
    (endP : ∀ s, Fin (nP s) → (Fin 4 → S)) (KP : ∀ s, Fin (nP s) → M4)
    (hsum : ∀ (k : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
      (s : Fin 4 → S) (Φ : Matrix W4 W4 ℂ → M4),
      ∑ l, Φ (leafKM (prepC k s) l) =
        ∑ p, ∑ l' : Fin (leafNM (k (tagP s p) (endP s p))),
          Φ (leafKM (k (tagP s p) (endP s p)) l' * APFTarget.kron (1 : M4) (KP s p)))
    (hleaf : ∀ (k : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
      (s : Fin 4 → S) (l : Fin (leafNM (prepC k s))), ∃ (p : Fin (nP s)) (l' : Fin (leafNM (k (tagP s p) (endP s p)))),
        leafKM (prepC k s) l = leafKM (k (tagP s p) (endP s p)) l' * APFTarget.kron (1 : M4) (KP s p) ∧
        leafEndM (prepC k s) l = leafEndM (k (tagP s p) (endP s p)) l')
    (hsucc : ∀ s p h, tagP s p = some h → (∀ x, ‖h.1 x‖ = 1) ∧ (∀ y, ‖h.2 y‖ = 1) ∧
      ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, KP s p *ᵥ v = c • flatRes h.1 h.2)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hq : ∀ s, Inv s → ∀ (v : Fin 2 × Fin 2 → ℂ), ∑ p, (if (tagP s p).isSome = true ∧
        meets (endP s p 0) (endP s p 2) = true ∧ meets (endP s p 1) (endP s p 3) = true then 0
      else startWeight (KP s p *ᵥ v)) ≤ (1 - q) * startWeight v)
    (hInvP : ∀ s, Inv s → ∀ p, Inv (endP s p))
    (hcorrs : ∀ δ' : ℝ, 0 < δ' → ∃ corrH : (Fin 2 → ℂ) → (Fin 2 → ℂ) → Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s,
        TreeM (JAct4 A meets) (jsem4 sem meets) s,
      (∀ h1 h2 s1 s2 m1 m2 v1 v2 s, ProductLeaves (corrH h1 h2 s1 s2 m1 m2 v1 v2 s)) ∧
      (∀ (h1 h2 : Fin 2 → ℂ), (∀ x, ‖h1 x‖ = 1) → (∀ y, ‖h2 y‖ = 1) → ∀ s1 s2 m1 m2 v1 v2 s,
        ‖v1‖ = 1 → ‖v2‖ = 1 → Inv s → NearR δ' (corrH h1 h2 s1 s2 m1 m2 v1 v2 s)
          (APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 h1 x))
            (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 h2 y)))) ∧
      (∀ h1 h2 s1 s2 m1 m2 v1 v2 s, Inv s → EndsIn Inv (corrH h1 h2 s1 s2 m1 m2 v1 v2 s))) :
    ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → S, Inv s →
      ∃ t : TreeM (JAct4 A meets) (jsem4 sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧ NearR δ t czM := by
  intro δ hδ s hs
  obtain ⟨corrH, hcl, hcn, hci⟩ := hcorrs (δ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity) (show 1 - q < 1 by linarith)
  refine ⟨retryTreeH sem meets prepC rd rdSide axis corrH N s,
    retryH_product sem meets prepC rd rdSide axis corrH hrd hcl nP tagP endP KP hleaf hsucc N s,
    retryH_ends sem meets prepC rd rdSide axis corrH Inv hInv hci nP tagP endP KP hleaf hInvP N s hs, ?_⟩
  have hn : NearR (2 * (1 - q) ^ N + δ / 2) (retryTreeH sem meets prepC rd rdSide axis corrH N s) czM :=
    fun w v i j => retry_near_HI sem meets prepC rd rdSide axis corrH hrd hax Inv hInv (δ / 2) (by positivity)
      hcn nP tagP endP KP hsum hsucc q hq1 hq hInvP N s hs w v i j
  exact APFSib.CZGateThm.nearR_mono _ _ (by linarith) hn

end Gate

section TheOneWorld

open APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

/-- **For the one world, given a prep with its chance where the carriers share a parity.** For row 173's sem and
any rule of meeting, with the x-reading (instrument 1) as the reading act, whose form and unit axes are the builder's
pass 314: given a prep that tells the phases, with its decomposition into paths acting on the helpers alone, its
resets to flat resources with unit phases where it tells phases, a chance q in (0, 1] from every start where the
carriers share a parity, and its keeping that, at every s0 whose carriers share a parity the joint fragment has a
SoundRep of rank four with ProcessRep, the state clause and KProcessUnitary. -/
theorem for_the_one_world_given_a_prep_with_its_chance_where_the_carriers_share_a_parity_the_joint_fragment_meets_KProcessUnitary :
    ∃ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) ∧
      ∀ (meets : Sit → Sit → Bool)
        (prepC : (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s) →
          ∀ s, TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s)
        (nP : (Fin 4 → Sit) → ℕ) (tagP : ∀ s, Fin (nP s) → Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
        (endP : ∀ s, Fin (nP s) → (Fin 4 → Sit)) (KP : ∀ s, Fin (nP s) → M4),
      (∀ (k : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s)
        (s : Fin 4 → Sit) (Φ : Matrix W4 W4 ℂ → M4),
        ∑ l, Φ (leafKM (prepC k s) l) =
          ∑ p, ∑ l' : Fin (leafNM (k (tagP s p) (endP s p))),
            Φ (leafKM (k (tagP s p) (endP s p)) l' * APFTarget.kron (1 : M4) (KP s p))) →
      (∀ (k : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s)
        (s : Fin 4 → Sit) (l : Fin (leafNM (prepC k s))),
        ∃ (p : Fin (nP s)) (l' : Fin (leafNM (k (tagP s p) (endP s p)))),
          leafKM (prepC k s) l = leafKM (k (tagP s p) (endP s p)) l' * APFTarget.kron (1 : M4) (KP s p) ∧
          leafEndM (prepC k s) l = leafEndM (k (tagP s p) (endP s p)) l') →
      (∀ s p h, tagP s p = some h → (∀ x, ‖h.1 x‖ = 1) ∧ (∀ y, ‖h.2 y‖ = 1) ∧
        ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, KP s p *ᵥ v = c • flatRes h.1 h.2) →
      ∀ q : ℝ, 0 < q → q ≤ 1 →
      (∀ s, APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 → ∀ (v : Fin 2 × Fin 2 → ℂ),
        ∑ p, (if (tagP s p).isSome = true ∧
          meets (endP s p 0) (endP s p 2) = true ∧ meets (endP s p 1) (endP s p 3) = true then 0
        else startWeight (KP s p *ᵥ v)) ≤ (1 - q) * startWeight v) →
      (∀ s, APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 → ∀ p,
        APFOne.Parity.par (endP s p 0).2.2 = APFOne.Parity.par (endP s p 1).2.2) →
      ∀ s0 : Fin 4 → Sit, APFOne.Parity.par (s0 0).2.2 = APFOne.Parity.par (s0 1).2.2 →
        ∃ R : APFTarget.SoundRep (APFSib.JointFrag.jointFragment sem meets s0), R.n = 4 ∧
          APFTarget.ProcessRep R (APFSib.JointFrag.jointProcs sem meets s0) ∧
          (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
            ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
          APFTarget.KProcessUnitary R (APFSib.JointFrag.jointProcs sem meets s0) := by
  obtain ⟨sem, h0, h1, h2, h3, H⟩ :=
    APFOne.LiftThm.for_the_one_world_given_trees_near_CZ_the_joint_fragment_meets_KProcessUnitary_on_rank_four
  obtain ⟨rdSide, axis, hc, hax⟩ := APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  have hrd : ∀ (x : Sit) (j : Fin (sem x ((fun _ => (1 : Fin 4)) x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x ((fun _ => (1 : Fin 4)) x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)) :=
    fun x j => by
      obtain ⟨κ, h⟩ := hc x j
      exact ⟨κ, _, h⟩
  refine ⟨sem, h0, h1, h2, h3, fun meets prepC nP tagP endP KP hsum hleaf hsucc q hq0 hq1 hq hInvP s0 hs0 => ?_⟩
  refine H meets ?_ s0 hs0
  exact the_retries_whose_prep_has_its_chance_where_the_condition_holds_are_the_chainings_CZ_gate sem meets prepC
    (fun _ => 1) rdSide axis hrd hax
    (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2)
    (fun s s' e0 e1 hs => by show APFOne.Parity.par (s' 0).2.2 = APFOne.Parity.par (s' 1).2.2; rw [← e0, ← e1]; exact hs)
    nP tagP endP KP hsum hleaf hsucc q hq0 hq1 hq hInvP
    (fun δ' hδ' => for_the_one_world_phase_corrections_near_their_mark sem h0 h2 meets δ' hδ')

end TheOneWorld

end APFSib.PhaseTryInvThm
