/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-13; not
 gated, not reviewed, not released, not built on the build box)
name: APFB06_held_family_world
title: The hypotheses of the held-family theorems are met together on a small supplied world
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Thm_APFB06_bridge_independence_eight (the world and its eight declared forms);
 Thm_APFB06_held_family_on_distinctions; Def_APFB06_PhysicalDomain.
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
purpose: a check against emptiness. In the world of the bridge-independence theorem, B06 holds in exactly
 the instantiation the held-family theorems ask for (distinction set the B02 domain read on physical
 objects, joint class the extensional one, record data read through the task correspondence), on the same
 data on which B02, B03 and B05 hold there. So those theorems are not vacuous, and their conclusions are
 obtained in the world.
not_claimed: anything about the physical inputs; that this world is a physical context.
-/
import Theorems.Thm_APFB06_bridge_independence_eight
import Theorems.Thm_APFB06_held_family_on_distinctions

set_option autoImplicit false
open APFPaper1.Continuation APFPaper1.Source

namespace APFB06.BridgeWorld

/-- B02's distinction domain in this world: the identity is the one distinction. -/
abbrev Delta : (g : Unit) → (Raw g → Bool) → Prop := fun _ d => d = id

theorem hresp (g : Unit) (d : {d : Raw g → Bool // Delta g d}) (x y : Raw g)
    (h : K g x = K g y) : d.val x = d.val y := by
  cases g
  rw [profile_inj x y h]

def idDist : {d : Raw () → Bool // Delta () d} := ⟨id, rfl⟩

def alignP : APFB06.OriginalAlignment (K ())
    (APFB06.physicalDomain (K ()) (Delta ()) (hresp ())) where
  carrier := APFB01.physicalClass (K ()) true
  carried := {APFB06.taskOfDistinction (K ()) (Delta ()) (hresp ()) idDist}
  active := by
    intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    rfl

def actualJointP : Set (Sigma fun g =>
    APFB06.OriginalAlignment (K g) (APFB06.physicalDomain (K g) (Delta g) (hresp g))) :=
  {⟨(), alignP⟩}

/-- B06 on this world in the instantiation of the held-family theorems. -/
theorem world_B06_on_domain :
    APFB06.AmendedB06_20260914 K
      (fun g => APFB06.physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (K g) (Delta g) (hresp g) t) s))
      wholeRes calibration C actualJointP := by
  have hserve : ∀ S : Finset (APFB06.Task (K ())
      (APFB06.physicalDomain (K ()) (Delta ()) (hresp ()))),
      proto0 ∈ APFB06.extensionalJoint (maint ())
        (fun p s t => suff () p s (APFB06.taskEquiv (K ()) (Delta ()) (hresp ()) t))
        (fun p t s => uses () p (APFB06.taskEquiv (K ()) (Delta ()) (hresp ()) t) s) S :=
    fun _ _ _ => ⟨Set.univ, fun r _ => Set.mem_univ r, trivial, trivial⟩
  refine ⟨⟨(), alignP⟩, Set.mem_singleton _, Finset.singleton_nonempty _, ?_, proto0,
    hserve _, true, ⟨false, one_runs⟩, budget _ _⟩
  refine le_trans (sInf_le ⟨proto0, hserve _, rfl⟩) ?_
  show ((1 : NNReal) : ENNReal) ≤ ((2 : NNReal) : ENNReal)
  exact ENNReal.coe_le_coe.mpr one_le_two

/-- B03 on the same data, as the third of the eight. -/
theorem world_B03 :
    APFB03.B03TaskCost (D := fun g => {d : Raw g → Bool // Delta g d})
      wholeRes calibration maint suff uses := eight_hold.2.2.1

/-- The B03 corollary applies in the world: the held family costs something within capacity. -/
theorem held_family_cost_pos_applies :
    ∃ o : Sigma fun g =>
        APFB06.OriginalAlignment (K g) (APFB06.physicalDomain (K g) (Delta g) (hresp g)),
      o ∈ actualJointP ∧
      0 < familyCost (wholeRes o.1) (calibration o.1) (maint o.1) (suff o.1) (uses o.1)
        (APFB06.heldDistinctions (K o.1) (Delta o.1) (hresp o.1) o.2) ∧
      0 < (C o.1 : ℝ) := by
  obtain ⟨o, ho, hpos, _, hC⟩ := APFB06.held_family_cost_pos K Delta hresp protocols maint suff
    uses wholeRes calibration C actualJointP world_B03 world_B06_on_domain
  exact ⟨o, ho, hpos, hC⟩

/-- The held family of the world's alignment is the one raw distinction, the identity. -/
theorem held_family_is_identity :
    APFB06.heldDistinctions (K ()) (Delta ()) (hresp ()) alignP = {idDist} := rfl

end APFB06.BridgeWorld

#print axioms APFB06.BridgeWorld.world_B06_on_domain
#print axioms APFB06.BridgeWorld.held_family_cost_pos_applies
