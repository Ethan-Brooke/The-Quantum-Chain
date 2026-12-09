/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_tries_whose_prep_tells_the_flat_resources_phases_are_the_chainings_CZ_gate_and_for_the_one_world_given_such_a_prep_the_joint_fragment_meets_KProcessUnitary
title: Tries whose prep tells the flat resource's phases are the chaining's CZ gate; and for the one world, given such a
 prep, the joint fragment meets KProcessUnitary on rank four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 13:39 Pacific: "proceed". This seat's NOTE of 13:27 (for the one world only prep and
 the readings are left) and its computation of the x-reading's branches (NOTE of this pass): the flat resource can
 be made exactly in the one world, but its phases are known only branch by branch, so the corrections must be
 steered on them.
status: THEOREMS. Items 1 to 5 on any world and any rule of meeting, with prep's decomposition and the slots as
 hypotheses. Items 6 and 7 for the one world.
statement:
 1. read_P_H, succ_near_H: the rest of a try from a multiple of a flat resource with unit phases h1, h2, with
    corrections' trees near the corrections for those phases where a condition on the carriers holds: each entry of
    the carriers' channel differs from |u|² · CZ v vᴴ CZᴴ by at most δ' |u|² |v|².
 2. chanW_prepC, total_prepC: from prep's decomposition into paths (each acting on the helpers alone and ending at a
    situation, told a resource's phases or nothing), the carriers' channel of prep with continuations is the sum over
    paths of each continuation's channel from that path's map on the helpers' start; and the paths' weights sum to
    the start's.
 3. retry_near_H: N tries whose prep tells the phases are, from every situation where the condition holds and every
    start of the helpers, near CZ with each entry of the difference at most (2 (1 - q)^N + δ') |w|² |v|².
 4. retryH_product, retryH_ends: their leaves are products, and they end where the condition holds.
 5. the_retries_whose_prep_tells_the_phases_are_the_chainings_CZ_gate: the chaining's hcz.
 6. for_the_one_world_phase_corrections_near_their_mark: the one world's corrections' trees for every pair of unit
    phases, from the builder's one-carrier trees (pass 313) through chain_closure.
 7. for_the_one_world_given_a_prep_that_tells_the_phases_the_joint_fragment_meets_KProcessUnitary_on_rank_four: for
    row 173's sem and any rule of meeting, given such a prep with its chance q, the readings' form with unit axes,
    and prep keeping the carriers' parity: at every s0 whose carriers share a parity, the joint fragment has a
    SoundRep of rank four with ProcessRep, the state clause and KProcessUnitary.
note: What is left for the one world's CZ gate is to build prep from the one world's instruments and prove its
 decomposition, resets, chance and parity, and the reading act's form. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged.
-/
import Definitions.Def_APFSib_ATryWhosePrepTellsTheFlatResourcesPhasesOnEachOfItsBranchesAndItsRetries
import Theorems.Thm_APFSib_with_corrections_near_their_mark_the_retries_are_the_chainings_CZ_gate_and_for_the_one_world_given_prep_and_readings_the_joint_fragment_meets_KProcessUnitary_on_rank_four

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.ResRetry APFSib.ResRetryThm APFOne.Chain APFSib.PhaseTry APFSib.NearCorrThm

namespace APFSib.PhaseTryThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section Try

variable {S : Type} {A : S → Type}

/-- The rest of a try read at a last corner of the helpers, from a multiple of a flat resource with phases h1, h2:
a multiple of the undone corrections for those phases times CZ. -/
theorem read_P_H (h : Fin 2 × Fin 2) (κ1 κ2 : ℂ) (y1 y2 : Fin 2 → ℂ) (s1' s2' m1 m2 : Bool) (v1 v2 : ℂ)
    (h1 h2 : Fin 2 → ℂ) (c : ℂ) :
    readOut h * (onWay4 3 (κ2 • vecMulVec y2 (rowAxis m2 v2)) * (onWay4 2 (κ1 • vecMulVec y1 (rowAxis m1 v1)) *
      (meetK4 1 3 s2' * (meetK4 0 2 s1' * resIn (c • flatRes h1 h2))))) =
    (κ1 * κ2 * y1 h.1 * y2 h.2 * (c * (1 / 4))) • (APFTarget.kron (Matrix.diagonal (corrC s1' s2' m1 v1 h1))
      (Matrix.diagonal (corrT s1' s2' m2 v2 h2)) * czM) := by
  have hasm := assembleR h s1' s2' m1 m2 v1 v2 (flatRes h1 h2) κ1 κ2 y1 y2 1 1
  rw [onWay4_id, onWay4_id, Matrix.mul_one, Matrix.mul_one, APFSib.ResWorldThm.kron_one_one4, Matrix.one_mul,
    cz_through_a_flat_resource, smul_smul] at hasm
  rw [resIn_smul]
  simp only [Matrix.mul_assoc, Matrix.mul_smul] at hasm ⊢
  rw [hasm, smul_smul]
  congr 1
  ring

theorem succ_near_H (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corr : Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (h1 h2 : Fin 2 → ℂ) (hh1 : ∀ x, ‖h1 x‖ = 1) (hh2 : ∀ y, ‖h2 y‖ = 1)
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hax : ∀ x, ‖axis x‖ = 1)
    (Inv : (Fin 4 → S) → Prop) (hInv : ∀ s s' : Fin 4 → S, s 0 = s' 0 → s 1 = s' 1 → Inv s → Inv s')
    (δ' : ℝ)
    (hN : ∀ s1 s2 m1 m2 v1 v2 s, ‖v1‖ = 1 → ‖v2‖ = 1 → Inv s → NearR δ' (corr s1 s2 m1 m2 v1 v2 s)
      (APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 h1 x))
        (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 h2 y))))
    (s1 : Fin 4 → S) (hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true) (hs1 : Inv s1) (c : ℂ)
    (v : Fin 2 × Fin 2 → ℂ) (i k : Fin 2 × Fin 2) :
    ‖(chanW (succTree sem meets rd rdSide axis corr s1 hc) (c • flatRes h1 h2)
        (vecMulVec v (star v)) -
      ((startWeight (c • flatRes h1 h2) : ℝ) : ℂ) • (czM * vecMulVec v (star v) * czMᴴ)) i k‖ ≤
      δ' * startWeight (c • flatRes h1 h2) * startWeight v := by
  choose κf yf hK using hrd
  set u := c • flatRes h1 h2 with hu
  set F : M4 → M4 := fun X => X * vecMulVec v (star v) * Xᴴ -
    ((Xᴴ * X) (0, 0) (0, 0)) • (czM * vecMulVec v (star v) * czMᴴ) with hF
  set W : M4 → ℝ := fun X => δ' * startWeight v * ((Xᴴ * X) (0, 0) (0, 0)).re with hW
  have key : ‖(∑ q : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc)) × (Fin 2 × Fin 2),
      F (readOut q.2 * leafKM (succTree sem meets rd rdSide axis corr s1 hc) q.1 * resIn u)) i k‖ ≤
      ∑ q : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc)) × (Fin 2 × Fin 2),
        W (readOut q.2 * leafKM (succTree sem meets rd rdSide axis corr s1 hc) q.1 * resIn u) := by
    unfold succTree
    refine step_bound F W i k _ _ _ _ (fun k1 => ?_)
    refine step_bound F W i k _ _ _ _ (fun k2 => ?_)
    refine step_bound F W i k _ _ _ _ (fun j1 => ?_)
    refine step_bound F W i k _ _ _ _ (fun j2 => ?_)
    simp only [jsem4, meetCA, meetTB]
    change Fin 2 at k1 k2
    change Fin (sem (s1 2) (rd (s1 2))).n at j1
    change Fin (sem (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)
      (rd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3))).n at j2
    have hn1 : ∀ x, ‖corrC (decide (k1 = 0)) (decide (k2 = 0)) (rdSide (s1 2) j1) (axis (s1 2)) h1 x‖ = 1 :=
      corrC_norm _ _ _ _ _ (hax _) hh1
    have hn2 : ∀ y, ‖corrT (decide (k1 = 0)) (decide (k2 = 0))
        (rdSide (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2)
        (axis (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)) h2 y‖ = 1 :=
      corrT_norm _ _ _ _ _ (hax _) hh2
    have e0 : ∀ (x y : S) (i : Fin 4), i ≠ 2 → i ≠ 3 → Function.update (Function.update s1 2 x) 3 y i = s1 i := by
      intro x y i h2 h3
      rw [Function.update_of_ne h3, Function.update_of_ne h2]
    have hInv' : Inv (Function.update (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1)) 3
        ((sem (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3)
          (rd (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3))).next j2)) :=
      hInv s1 _ (e0 _ _ 0 (by decide) (by decide)).symm (e0 _ _ 1 (by decide) (by decide)).symm hs1
    refine leaf_bound sem meets _ δ' _ _ (unit_diag_iso _ _ hn1 hn2) (undo_corr _ _ hn1 hn2)
      (hN _ _ _ _ _ _ _ (hax _) (hax _) hInv') _
      (fun h => κf (s1 2) j1 * κf (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2 *
        yf (s1 2) j1 h.1 * yf (Function.update s1 2 ((sem (s1 2) (rd (s1 2))).next j1) 3) j2 h.2 * (c * (1 / 4)))
      (fun h => ?_) v i k
    simp only [hK]
    exact read_P_H h _ _ _ _ _ _ _ _ _ _ h1 h2 c
  have htot := chan_total sem meets (succTree sem meets rd rdSide axis corr s1 hc) u
  have e00 : (∑ q : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc)) × (Fin 2 × Fin 2),
      (readOut q.2 * leafKM (succTree sem meets rd rdSide axis corr s1 hc) q.1 * resIn u)ᴴ *
        (readOut q.2 * leafKM (succTree sem meets rd rdSide axis corr s1 hc) q.1 * resIn u)) (0, 0) (0, 0) =
      ((startWeight u : ℝ) : ℂ) := by
    rw [htot]; simp
  have hsF : ∑ q : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc)) × (Fin 2 × Fin 2),
      F (readOut q.2 * leafKM (succTree sem meets rd rdSide axis corr s1 hc) q.1 * resIn u) =
      chanW (succTree sem meets rd rdSide axis corr s1 hc) u (vecMulVec v (star v)) -
        ((startWeight u : ℝ) : ℂ) • (czM * vecMulVec v (star v) * czMᴴ) := by
    rw [hF, Finset.sum_sub_distrib, ← Finset.sum_smul, ← e00, Matrix.sum_apply]
    rfl
  have hsW : ∑ q : Fin (leafNM (succTree sem meets rd rdSide axis corr s1 hc)) × (Fin 2 × Fin 2),
      W (readOut q.2 * leafKM (succTree sem meets rd rdSide axis corr s1 hc) q.1 * resIn u) =
      δ' * startWeight v * startWeight u := by
    rw [hW, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.sum_apply, e00, Complex.ofReal_re]
  rw [hsF, hsW] at key
  calc _ ≤ δ' * startWeight v * startWeight u := key
    _ = δ' * startWeight u * startWeight v := by ring

end Try

section Spec

variable {S : Type} {A : S → Type}

/-- The carriers' channel of prep with continuations, read through its decomposition: the sum over prep's paths of
each continuation's channel, from that path's map on the helpers' start. -/
theorem chanW_prepC (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prepC : (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) →
      ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (nP : (Fin 4 → S) → ℕ) (tagP : ∀ s, Fin (nP s) → Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
    (endP : ∀ s, Fin (nP s) → (Fin 4 → S)) (KP : ∀ s, Fin (nP s) → M4)
    (hsum : ∀ (k : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
      (s : Fin 4 → S) (Φ : Matrix W4 W4 ℂ → M4),
      ∑ l, Φ (leafKM (prepC k s) l) =
        ∑ p, ∑ l' : Fin (leafNM (k (tagP s p) (endP s p))),
          Φ (leafKM (k (tagP s p) (endP s p)) l' * APFTarget.kron (1 : M4) (KP s p)))
    (k : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (s : Fin 4 → S) (w : Fin 2 × Fin 2 → ℂ) (ρ : M4) :
    chanW (prepC k s) w ρ = ∑ p, chanW (k (tagP s p) (endP s p)) (KP s p *ᵥ w) ρ := by
  unfold chanW
  rw [Fintype.sum_prod_type, hsum k s (fun L => ∑ h, (readOut h * L * resIn w) * ρ * (readOut h * L * resIn w)ᴴ)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun l' _ => Finset.sum_congr rfl (fun h _ => ?_))
  rw [Matrix.mul_assoc (readOut h), Matrix.mul_assoc _ (APFTarget.kron (1 : M4) (KP s p)), kron1_resIn,
    ← Matrix.mul_assoc]

/-- The weights of prep's paths from a start of the helpers sum to the start's weight. -/
theorem total_prepC (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prepC : (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) →
      ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (nP : (Fin 4 → S) → ℕ) (tagP : ∀ s, Fin (nP s) → Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
    (endP : ∀ s, Fin (nP s) → (Fin 4 → S)) (KP : ∀ s, Fin (nP s) → M4)
    (hsum : ∀ (k : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
      (s : Fin 4 → S) (Φ : Matrix W4 W4 ℂ → M4),
      ∑ l, Φ (leafKM (prepC k s) l) =
        ∑ p, ∑ l' : Fin (leafNM (k (tagP s p) (endP s p))),
          Φ (leafKM (k (tagP s p) (endP s p)) l' * APFTarget.kron (1 : M4) (KP s p)))
    (s : Fin 4 → S) (w : Fin 2 × Fin 2 → ℂ) :
    ∑ p, startWeight (KP s p *ᵥ w) = startWeight w := by
  have ht := chan_total sem meets (prepC (fun _ s => .done s) s) w
  rw [Fintype.sum_prod_type, hsum (fun _ s => .done s) s
    (fun L => ∑ h, (readOut h * L * resIn w)ᴴ * (readOut h * L * resIn w))] at ht
  have e : ∀ p, ∑ l' : Fin (leafNM (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) (endP s p))),
      ∑ h, (readOut h * (leafKM (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) (endP s p)) l' *
        APFTarget.kron (1 : M4) (KP s p)) * resIn w)ᴴ *
        (readOut h * (leafKM (TreeM.done (B := JAct4 A meets) (isem := jsem4 sem meets) (endP s p)) l' *
          APFTarget.kron (1 : M4) (KP s p)) * resIn w) =
      ((startWeight (KP s p *ᵥ w) : ℝ) : ℂ) • (1 : M4) := by
    intro p
    show ∑ _l : Fin 1, _ = _
    rw [Fin.sum_univ_one]
    have e2 : ∀ h, readOut h * ((1 : Matrix W4 W4 ℂ) * APFTarget.kron (1 : M4) (KP s p)) * resIn w =
        (KP s p *ᵥ w) h • (1 : M4) := by
      intro h
      rw [Matrix.one_mul, Matrix.mul_assoc, kron1_resIn, readOut_resIn]
    simp only [leafKM]
    rw [Finset.sum_congr rfl (fun h _ => by rw [e2 h])]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, ← Finset.sum_smul]
    congr 1
    rw [APFOne.ChainThm.sw_cast]
  rw [Finset.sum_congr rfl (fun p _ => e p), ← Finset.sum_smul] at ht
  have h00 := congrFun (congrFun ht (0, 0)) (0, 0)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  exact_mod_cast h00

/-- **N tries whose prep tells the phases.** With the readings' form and unit axes, corrections' trees near the
corrections for every pair of unit phases where a condition on the carriers holds, and prep's decomposition, its
resets to flat resources with unit phases, its chance q and its keeping the condition: from every situation where the
condition holds and every start w of the helpers, on every v vᴴ, each entry of the carriers' channel of N tries
differs from |w|² · CZ v vᴴ CZᴴ by at most (2 (1 - q)^N + δ') |w|² |v|². -/
theorem retry_near_H (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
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
    (hq : ∀ s (v : Fin 2 × Fin 2 → ℂ), ∑ p, (if (tagP s p).isSome = true ∧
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
          gcongr; exact hq s w
      _ = (2 * (1 - q) ^ (N + 1) + δ') * startWeight w * startWeight v := by ring

/-- Every leaf of N tries whose prep tells the phases is a product, where prep acts on the helpers alone and resets
them to a flat resource where it says so, and the corrections' trees have product leaves. -/
theorem retryH_product (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prepC : (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) →
      ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corrH : (Fin 2 → ℂ) → (Fin 2 → ℂ) → Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s,
      TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hrd : ∀ (x : S) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
      (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x)))
    (hcorr : ∀ h1 h2 s1 s2 m1 m2 v1 v2 s, ProductLeaves (corrH h1 h2 s1 s2 m1 m2 v1 v2 s))
    (nP : (Fin 4 → S) → ℕ) (tagP : ∀ s, Fin (nP s) → Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
    (endP : ∀ s, Fin (nP s) → (Fin 4 → S)) (KP : ∀ s, Fin (nP s) → M4)
    (hleaf : ∀ (k : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
      (s : Fin 4 → S) (l : Fin (leafNM (prepC k s))), ∃ (p : Fin (nP s)) (l' : Fin (leafNM (k (tagP s p) (endP s p)))),
        leafKM (prepC k s) l = leafKM (k (tagP s p) (endP s p)) l' * APFTarget.kron (1 : M4) (KP s p) ∧
        leafEndM (prepC k s) l = leafEndM (k (tagP s p) (endP s p)) l')
    (hsucc : ∀ s p h, tagP s p = some h → (∀ x, ‖h.1 x‖ = 1) ∧ (∀ y, ‖h.2 y‖ = 1) ∧
      ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, KP s p *ᵥ v = c • flatRes h.1 h.2) :
    ∀ (N : ℕ) (s : Fin 4 → S), ProductLeaves (retryTreeH sem meets prepC rd rdSide axis corrH N s) := by
  intro N
  induction N with
  | zero =>
    intro s l
    exact APFOne.ChainThm.done_product (Bt := JAct4 A meets) (isem := jsem4 sem meets) s l
  | succ N ih =>
    have kp : ∀ (o : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ))) (s1 : Fin 4 → S) (Kh : M4),
        (∀ h, o = some h → ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, Kh *ᵥ v = c • flatRes h.1 h.2) →
        ∀ l' : Fin (leafNM (Option.elim o (retryTreeH sem meets prepC rd rdSide axis corrH N s1) (fun h =>
          if hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
            succTree sem meets rd rdSide axis (corrH h.1 h.2) s1 hc
          else retryTreeH sem meets prepC rd rdSide axis corrH N s1))),
        ∃ A' B' : M4, leafKM (Option.elim o (retryTreeH sem meets prepC rd rdSide axis corrH N s1) (fun h =>
          if hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
            succTree sem meets rd rdSide axis (corrH h.1 h.2) s1 hc
          else retryTreeH sem meets prepC rd rdSide axis corrH N s1)) l' * APFTarget.kron (1 : M4) Kh =
            APFTarget.kron A' B' := by
      intro o s1 Kh ho
      cases o with
      | none =>
        intro l'
        obtain ⟨A', B', hAB⟩ := ih s1 l'
        refine ⟨A' * 1, B' * Kh, ?_⟩
        show leafKM (retryTreeH sem meets prepC rd rdSide axis corrH N s1) l' * _ = _
        rw [hAB, kron_mulG]
      | some h =>
        intro l'
        rcases leaf_diteM _ _ _ l' with ⟨hc, l3, e2⟩ | ⟨hc, l3, e2⟩
        · obtain ⟨φ, hφ⟩ := APFSib.CZGateThm.rank_one_of_cols Kh _ (ho h rfl)
          obtain ⟨A', B', hAB⟩ := succ_leaf_product' sem meets rd rdSide axis (corrH h.1 h.2) hrd
            (hcorr h.1 h.2) s1 hc l3 (flatRes h.1 h.2) φ
          refine ⟨A', B', ?_⟩
          rw [show leafKM (Option.elim (some h) (retryTreeH sem meets prepC rd rdSide axis corrH N s1) (fun h =>
            if hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
              succTree sem meets rd rdSide axis (corrH h.1 h.2) s1 hc
            else retryTreeH sem meets prepC rd rdSide axis corrH N s1)) l' = _ from e2, hφ]
          exact hAB
        · obtain ⟨A', B', hAB⟩ := ih s1 l3
          refine ⟨A' * 1, B' * Kh, ?_⟩
          rw [show leafKM (Option.elim (some h) (retryTreeH sem meets prepC rd rdSide axis corrH N s1) (fun h =>
            if hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
              succTree sem meets rd rdSide axis (corrH h.1 h.2) s1 hc
            else retryTreeH sem meets prepC rd rdSide axis corrH N s1)) l' = _ from e2, hAB, kron_mulG]
    intro s l
    obtain ⟨p, l', e, -⟩ := hleaf _ s l
    rw [show leafKM (retryTreeH sem meets prepC rd rdSide axis corrH (N + 1) s) l = _ from e]
    exact kp (tagP s p) (endP s p) (KP s p) (fun h hh => (hsucc s p h hh).2.2) l'

/-- N tries whose prep tells the phases end where a condition on the carriers holds, when prep's paths and the
corrections keep it. -/
theorem retryH_ends (sem : ∀ s, A s → Inst S) (meets : S → S → Bool)
    (prepC : (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) →
      ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (rd : ∀ x : S, A x) (rdSide : ∀ x : S, Fin (sem x (rd x)).n → Bool) (axis : S → ℂ)
    (corrH : (Fin 2 → ℂ) → (Fin 2 → ℂ) → Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s,
      TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (Inv : (Fin 4 → S) → Prop) (hInv : ∀ s s' : Fin 4 → S, s 0 = s' 0 → s 1 = s' 1 → Inv s → Inv s')
    (hci : ∀ h1 h2 s1 s2 m1 m2 v1 v2 s, Inv s → EndsIn Inv (corrH h1 h2 s1 s2 m1 m2 v1 v2 s))
    (nP : (Fin 4 → S) → ℕ) (tagP : ∀ s, Fin (nP s) → Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
    (endP : ∀ s, Fin (nP s) → (Fin 4 → S)) (KP : ∀ s, Fin (nP s) → M4)
    (hleaf : ∀ (k : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
      (s : Fin 4 → S) (l : Fin (leafNM (prepC k s))), ∃ (p : Fin (nP s)) (l' : Fin (leafNM (k (tagP s p) (endP s p)))),
        leafKM (prepC k s) l = leafKM (k (tagP s p) (endP s p)) l' * APFTarget.kron (1 : M4) (KP s p) ∧
        leafEndM (prepC k s) l = leafEndM (k (tagP s p) (endP s p)) l')
    (hInvP : ∀ s, Inv s → ∀ p, Inv (endP s p)) :
    ∀ (N : ℕ) (s : Fin 4 → S), Inv s → EndsIn Inv (retryTreeH sem meets prepC rd rdSide axis corrH N s) := by
  intro N
  induction N with
  | zero => intro s hs _; exact hs
  | succ N ih =>
    have ke : ∀ (o : Option ((Fin 2 → ℂ) × (Fin 2 → ℂ))) (s1 : Fin 4 → S), Inv s1 →
        EndsIn Inv (Option.elim o (retryTreeH sem meets prepC rd rdSide axis corrH N s1) (fun h =>
          if hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
            succTree sem meets rd rdSide axis (corrH h.1 h.2) s1 hc
          else retryTreeH sem meets prepC rd rdSide axis corrH N s1)) := by
      intro o s1 hs1
      cases o with
      | none => exact ih s1 hs1
      | some h =>
        show EndsIn Inv (if hc : meets (s1 0) (s1 2) = true ∧ meets (s1 1) (s1 3) = true then
            succTree sem meets rd rdSide axis (corrH h.1 h.2) s1 hc
          else retryTreeH sem meets prepC rd rdSide axis corrH N s1)
        split
        · exact APFSib.CZGateThm.succ_ends_of_corr sem meets rd rdSide axis (corrH h.1 h.2) Inv hInv
            (hci h.1 h.2) s1 _ hs1
        · exact ih s1 hs1
    intro s hs l
    obtain ⟨p, l', -, e⟩ := hleaf _ s l
    rw [show leafEndM (retryTreeH sem meets prepC rd rdSide axis corrH (N + 1) s) l = _ from e]
    exact ke (tagP s p) (endP s p) (hInvP s hs p) l'

end Spec

section Gate

variable {S : Type} {A : S → Type}

/-- **The CZ gate from tries whose prep tells the phases.** With the readings' form and unit axes; prep's
decomposition, its resets to flat resources with unit phases where it says so, a chance q above nought per try from
every start, and its keeping a condition on the carriers alone; and, for every δ' above nought, corrections' trees for
every pair of unit phases with product leaves, near the corrections where the condition holds and keeping it: for
every δ above nought and every situation where the condition holds, some number of tries is a tree with product
leaves, ending where the condition holds, NearR δ to CZ. This is the chaining's hcz. -/
theorem the_retries_whose_prep_tells_the_phases_are_the_chainings_CZ_gate (sem : ∀ s, A s → Inst S)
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
    (hq : ∀ s (v : Fin 2 × Fin 2 → ℂ), ∑ p, (if (tagP s p).isSome = true ∧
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
    fun w v i j => retry_near_H sem meets prepC rd rdSide axis corrH hrd hax Inv hInv (δ / 2) (by positivity)
      hcn nP tagP endP KP hsum hsucc q hq1 hq hInvP N s hs w v i j
  exact APFSib.CZGateThm.nearR_mono _ _ (by linarith) hn

end Gate

section TheOneWorld

open APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

local notation "M2'" => Matrix (Fin 2) (Fin 2) ℂ

/-- **For the one world, corrections near their mark for every pair of unit phases.** With the clean gadget and the quarter word as instruments 0
and 2, for any rule of meeting and every δ' above nought, there are corrections' trees with product leaves which,
where the two carriers share a parity, are near the corrections with δ' for every pair of unit axes, and keep the
carriers' parity. They are grafts of the builder's one-carrier trees (row 193, pass 313). -/
theorem for_the_one_world_phase_corrections_near_their_mark (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h0 : ∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ corrH : (Fin 2 → ℂ) → (Fin 2 → ℂ) → Bool → Bool → Bool → Bool → ℂ → ℂ → ∀ s : Fin 4 → Sit,
        TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s,
      (∀ h1 h2 s1 s2 m1 m2 v1 v2 s, ProductLeaves (corrH h1 h2 s1 s2 m1 m2 v1 v2 s)) ∧
      (∀ (h1 h2 : Fin 2 → ℂ), (∀ x, ‖h1 x‖ = 1) → (∀ y, ‖h2 y‖ = 1) → ∀ s1 s2 m1 m2 v1 v2 s,
        ‖v1‖ = 1 → ‖v2‖ = 1 → APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 →
        NearR δ' (corrH h1 h2 s1 s2 m1 m2 v1 v2 s)
          (APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 h1 x))
            (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 h2 y)))) ∧
      (∀ h1 h2 s1 s2 m1 m2 v1 v2 s, APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 →
        EndsIn (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2)
          (corrH h1 h2 s1 s2 m1 m2 v1 v2 s)) := by
  set Inv : (Fin 4 → Sit) → Prop := fun s => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 with hInvd
  obtain ⟨hl, hr⟩ := APFOne.LiftThm.gates_on_one_carrier sem meets (fun _ b => bif b then (2 : Fin 4) else 0) Inv
    (fun s b j hs => by
      show APFOne.Parity.par ((Function.update s 0 _) 0).2.2 = APFOne.Parity.par ((Function.update s 0 _) 1).2.2
      rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        APFOne.LiftThm.restricted_keeps_parity sem h0 h2 (s 0) b j]
      exact hs)
    (fun s b j hs => by
      show APFOne.Parity.par ((Function.update s 1 _) 0).2.2 = APFOne.Parity.par ((Function.update s 1 _) 1).2.2
      rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
        APFOne.LiftThm.restricted_keeps_parity sem h0 h2 (s 1) b j]
      exact hs)
    (fun x V hV ε hε => APFOne.LiftThm.the_gadget_and_quarter_word_alone_come_near_every_unitary sem h0 h2 x V hV ε hε)
  set Fam : Set M4 := {g | (∃ V : M2', Vᴴ * V = 1 ∧ g = APFTarget.kron V 1) ∨
    (∃ V : M2', Vᴴ * V = 1 ∧ g = APFTarget.kron 1 V)} with hFam
  have hgate : ∀ g ∈ Fam, gᴴ * g = 1 ∧ ∀ δ : ℝ, 0 < δ → ∀ s : Fin 4 → Sit, Inv s →
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s, ProductLeaves t ∧ EndsIn Inv t ∧
        NearR δ t g := by
    rintro g (⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩)
    · exact ⟨APFOne.ChainThm.kron_left_unitary V hV, fun δ hδ s hs => hl V hV δ hδ s hs⟩
    · exact ⟨APFOne.ChainThm.kron_right_unitary V hV, fun δ hδ s hs => hr V hV δ hδ s hs⟩
  have hcl := APFOne.ChainThm.chain_closure (jsem4_complete sem meets) Inv Fam hgate
  have hex : ∀ (h1 h2 : Fin 2 → ℂ) (s1 s2 m1 m2 : Bool) (v1 v2 : ℂ) (s : Fin 4 → Sit),
      ∃ t : TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s, ProductLeaves t ∧
        ((∀ x, ‖h1 x‖ = 1) → (∀ y, ‖h2 y‖ = 1) → ‖v1‖ = 1 → ‖v2‖ = 1 → Inv s → NearR δ' t
          (APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 h1 x))
            (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 h2 y)))) ∧
        (Inv s → EndsIn Inv t) := by
    intro h1 h2 s1 s2 m1 m2 v1 v2 s
    by_cases h : (∀ x, ‖h1 x‖ = 1) ∧ (∀ y, ‖h2 y‖ = 1) ∧ ‖v1‖ = 1 ∧ ‖v2‖ = 1 ∧ Inv s
    · obtain ⟨hh1, hh2, hv1, hv2, hs⟩ := h
      have hn1 : ∀ x, ‖corrC s1 s2 m1 v1 h1 x‖ = 1 := corrC_norm _ _ _ _ _ hv1 hh1
      have hn2 : ∀ y, ‖corrT s1 s2 m2 v2 h2 y‖ = 1 := corrT_norm _ _ _ _ _ hv2 hh2
      have hmem : APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 h1 x))
          (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 h2 y)) ∈ Submonoid.closure Fam := by
        have e : APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 h1 x))
            (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 h2 y)) =
            APFTarget.kron (Matrix.diagonal fun x => star (corrC s1 s2 m1 v1 h1 x)) (1 : M2') *
              APFTarget.kron (1 : M2') (Matrix.diagonal fun y => star (corrT s1 s2 m2 v2 h2 y)) := by
          rw [kron_mulG, Matrix.mul_one, Matrix.one_mul]
        rw [e]
        exact Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inl ⟨_, diag_unit_of_norm _ hn1, rfl⟩))
          (Submonoid.subset_closure (Or.inr ⟨_, diag_unit_of_norm _ hn2, rfl⟩))
      obtain ⟨t, hp, he, hn⟩ := (hcl _ hmem).2 δ' hδ' s hs
      exact ⟨t, hp, fun _ _ _ _ _ => hn, fun _ => he⟩
    · refine ⟨.done s, APFOne.ChainThm.done_product s, fun hh1 hh2 hv1 hv2 hs => absurd ⟨hh1, hh2, hv1, hv2, hs⟩ h,
        fun hs _ => hs⟩
  choose corr hp hn he using hex
  exact ⟨corr, hp, fun h1 h2 hh1 hh2 s1 s2 m1 m2 v1 v2 s hv1 hv2 hs => hn h1 h2 s1 s2 m1 m2 v1 v2 s hh1 hh2 hv1 hv2 hs,
    fun h1 h2 s1 s2 m1 m2 v1 v2 s hs => he h1 h2 s1 s2 m1 m2 v1 v2 s hs⟩

/-- **For the one world, given a prep that tells the phases and the readings, the joint fragment meets
KProcessUnitary on rank four.** Row 173's sem, with the one world's four raw instruments. For any rule of meeting,
any prep given as a tree builder with continuations, any reading act, sides and axes, with: the readings' form and
unit axes; prep's decomposition into paths, each acting on the helpers alone and ending somewhere, told the phases of
the flat resource it made there or nothing; its resets to flat resources with unit phases where it says so; a chance
q above nought per try from every start; and its keeping the carriers' parity: for every s0 whose carriers share a
parity, the joint fragment at s0 has a SoundRep of rank four with ProcessRep, the state clause and KProcessUnitary. -/
theorem for_the_one_world_given_a_prep_that_tells_the_phases_the_joint_fragment_meets_KProcessUnitary_on_rank_four :
    ∃ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) ∧
      ∀ (meets : Sit → Sit → Bool)
        (prepC : (Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)) → ∀ s, TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s) →
          ∀ s, TreeM (JAct4 (fun _ => Fin 4) meets) (jsem4 sem meets) s)
        (rd : Sit → Fin 4) (rdSide : ∀ x : Sit, Fin (sem x (rd x)).n → Bool) (axis : Sit → ℂ),
      (∀ (x : Sit) (j : Fin (sem x (rd x)).n), ∃ (κ : ℂ) (y : Fin 2 → ℂ),
        (sem x (rd x)).K j = κ • Matrix.vecMulVec y (rowAxis (rdSide x j) (axis x))) →
      (∀ x, ‖axis x‖ = 1) →
      ∀ (nP : (Fin 4 → Sit) → ℕ) (tagP : ∀ s, Fin (nP s) → Option ((Fin 2 → ℂ) × (Fin 2 → ℂ)))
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
      (∀ s (v : Fin 2 × Fin 2 → ℂ), ∑ p, (if (tagP s p).isSome = true ∧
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
  refine ⟨sem, h0, h1, h2, h3, fun meets prepC rd rdSide axis hrd hax nP tagP endP KP hsum hleaf hsucc q hq0 hq1 hq
    hInvP s0 hs0 => ?_⟩
  refine H meets ?_ s0 hs0
  exact the_retries_whose_prep_tells_the_phases_are_the_chainings_CZ_gate sem meets prepC rd rdSide axis hrd hax
    (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2)
    (fun s s' e0 e1 hs => by show APFOne.Parity.par (s' 0).2.2 = APFOne.Parity.par (s' 1).2.2; rw [← e0, ← e1]; exact hs)
    nP tagP endP KP hsum hleaf hsucc q hq0 hq1 hq hInvP
    (fun δ' hδ' => for_the_one_world_phase_corrections_near_their_mark sem h0 h2 meets δ' hδ')

end TheOneWorld

end APFSib.PhaseTryThm
