/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_tries_whose_prep_has_a_chance_set_by_the_carriers_situations_are_the_chainings_CZ_gate_and_for_the_one_world_given_such_a_prep_KProcessUnitary_on_the_joint
title: Tries whose prep has a chance set by the carriers' situations are the chaining's CZ gate; and for the one world,
 given such a prep, KProcessUnitary on the joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 15:05 Pacific: "Proceed". The builder's MATCHED_READING of 15:05, section 5: one q for
 every start where the carriers share a parity cannot be had in the one world, since after their meeting the helpers
 walk by the quarter word alone, a fair walk in three dimensions; he proposes a chance set by the carriers' two
 situations, which prep keeps. This seat's row 200 (APFSib.PhaseTryInvThm).
status: THEOREMS. Item 1 on any world and any rule of meeting; item 2 for the one world.
statement:
 1. the_retries_whose_prep_has_a_chance_set_by_the_carriers_are_the_chainings_CZ_gate: with prep's chance q(c, t)
    in (0, 1] for every pair of carriers' situations, asked where the condition holds, and prep leaving the carriers
    where they are: the chaining's hcz. The proof is row 200's, applied for each start to the condition with the
    carriers held at that start's situations, where the chance is one number.
 2. for_the_one_world_given_a_prep_with_a_chance_set_by_the_carriers_the_joint_fragment_meets_KProcessUnitary: for
    row 173's sem and any rule of meeting, with the x-reading as the reading act (pass 314), given such a prep that
    tells the phases, keeps the carriers' parity and leaves the carriers where they are: at every s0 whose carriers
    share a parity, the joint fragment has a SoundRep of rank four with ProcessRep, the state clause and
    KProcessUnitary.
note: Version of 15:56: the name line carries no prefix; nothing else changed. The builder's proposal, typed. What is left for the one world is such a prep: the walks home with a chance from
 every distance (the recurrence), the making, and the walks out across the fixed distance between the carriers. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_tries_whose_prep_tells_the_phases_need_their_chance_only_where_the_carriers_share_a_parity_and_for_the_one_world_the_x_reading_gives_the_readings

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.ResRetry APFSib.ResRetryThm APFOne.Chain APFSib.PhaseTry APFSib.NearCorrThm APFSib.PhaseTryThm
  APFSib.PhaseTryInvThm

namespace APFSib.PhaseTryCarThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

section Gate

variable {S : Type} {A : S → Type}

/-- **The CZ gate from tries whose prep has a chance set by the carriers' situations.** As row 200's gate, with
prep's chance q a function of the two carriers' situations, above nought and at most one for every pair, and prep
leaving the carriers where they are. For every δ above nought and every situation where the condition holds, some
number of tries is a tree with product leaves, ending where the condition holds, NearR δ to CZ: the chaining's hcz.
The number of tries depends on the carriers' situations. -/
theorem the_retries_whose_prep_has_a_chance_set_by_the_carriers_are_the_chainings_CZ_gate (sem : ∀ s, A s → Inst S)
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
    (q : S → S → ℝ) (hq0 : ∀ c t, 0 < q c t) (hq1 : ∀ c t, q c t ≤ 1)
    (hq : ∀ s, Inv s → ∀ (v : Fin 2 × Fin 2 → ℂ), ∑ p, (if (tagP s p).isSome = true ∧
        meets (endP s p 0) (endP s p 2) = true ∧ meets (endP s p 1) (endP s p 3) = true then 0
      else startWeight (KP s p *ᵥ v)) ≤ (1 - q (s 0) (s 1)) * startWeight v)
    (hkeep : ∀ s p, endP s p 0 = s 0 ∧ endP s p 1 = s 1)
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
  have hq0' := hq0 (s 0) (s 1)
  have hq1' := hq1 (s 0) (s 1)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity) (show 1 - q (s 0) (s 1) < 1 by linarith)
  set Inv' : (Fin 4 → S) → Prop := fun s' => Inv s' ∧ s' 0 = s 0 ∧ s' 1 = s 1 with hInv'
  refine ⟨retryTreeH sem meets prepC rd rdSide axis corrH N s,
    retryH_product sem meets prepC rd rdSide axis corrH hrd hcl nP tagP endP KP hleaf hsucc N s,
    retryH_ends sem meets prepC rd rdSide axis corrH Inv hInv hci nP tagP endP KP hleaf hInvP N s hs, ?_⟩
  have hn : NearR (2 * (1 - q (s 0) (s 1)) ^ N + δ / 2) (retryTreeH sem meets prepC rd rdSide axis corrH N s) czM :=
    fun w v i j => retry_near_HI sem meets prepC rd rdSide axis corrH hrd hax Inv'
      (fun s1 s2 e0 e1 h => ⟨hInv s1 s2 e0 e1 h.1, e0 ▸ h.2.1, e1 ▸ h.2.2⟩) (δ / 2) (by positivity)
      (fun h1 h2 hh1 hh2 s1 s2 m1 m2 v1 v2 s' hv1 hv2 hs' => hcn h1 h2 hh1 hh2 s1 s2 m1 m2 v1 v2 s' hv1 hv2 hs'.1)
      nP tagP endP KP hsum hsucc (q (s 0) (s 1)) hq1'
      (fun s' hs' v => by
        have := hq s' hs'.1 v
        rw [hs'.2.1, hs'.2.2] at this
        exact this)
      (fun s' hs' p => ⟨hInvP s' hs'.1 p, (hkeep s' p).1.trans hs'.2.1, (hkeep s' p).2.trans hs'.2.2⟩)
      N s ⟨hs, rfl, rfl⟩ w v i j
  exact APFSib.CZGateThm.nearR_mono _ _ (by linarith) hn

end Gate

section TheOneWorld

open APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

/-- **For the one world, given a prep with a chance set by the carriers.** For row 173's sem and any rule of meeting,
with the x-reading (instrument 1) as the reading act, whose form and unit axes are the builder's pass 314: given a prep
that tells the phases, with its decomposition into paths acting on the helpers alone, its resets to flat resources
with unit phases where it tells phases, a chance q(c, t) in (0, 1] set by the carriers' two situations from every start
where the carriers share a parity, its leaving the carriers where they are and its keeping that parity, at every s0
whose carriers share a parity the joint fragment has a SoundRep of rank four with ProcessRep, the state clause and
KProcessUnitary. -/
theorem for_the_one_world_given_a_prep_with_a_chance_set_by_the_carriers_the_joint_fragment_meets_KProcessUnitary :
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
      ∀ q : Sit → Sit → ℝ, (∀ c t, 0 < q c t) → (∀ c t, q c t ≤ 1) →
      (∀ s, APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2 → ∀ (v : Fin 2 × Fin 2 → ℂ),
        ∑ p, (if (tagP s p).isSome = true ∧
          meets (endP s p 0) (endP s p 2) = true ∧ meets (endP s p 1) (endP s p 3) = true then 0
        else startWeight (KP s p *ᵥ v)) ≤ (1 - q (s 0) (s 1)) * startWeight v) →
      (∀ s p, endP s p 0 = s 0 ∧ endP s p 1 = s 1) →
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
  refine ⟨sem, h0, h1, h2, h3, fun meets prepC nP tagP endP KP hsum hleaf hsucc q hq0 hq1 hq hkeep hInvP s0 hs0 => ?_⟩
  refine H meets ?_ s0 hs0
  exact the_retries_whose_prep_has_a_chance_set_by_the_carriers_are_the_chainings_CZ_gate sem meets prepC
    (fun _ => 1) rdSide axis hrd hax
    (fun s : Fin 4 → Sit => APFOne.Parity.par (s 0).2.2 = APFOne.Parity.par (s 1).2.2)
    (fun s s' e0 e1 hs => by show APFOne.Parity.par (s' 0).2.2 = APFOne.Parity.par (s' 1).2.2; rw [← e0, ← e1]; exact hs)
    nP tagP endP KP hsum hleaf hsucc q hq0 hq1 hq hkeep hInvP
    (fun δ' hδ' => for_the_one_world_phase_corrections_near_their_mark sem h0 h2 meets δ' hδ')

end TheOneWorld

end APFSib.PhaseTryCarThm
