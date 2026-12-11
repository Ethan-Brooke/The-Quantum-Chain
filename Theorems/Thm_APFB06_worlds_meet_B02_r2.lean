/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-14; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFB06_worlds_meet_B02_r2
title: The supplied worlds of this seat's independence results also meet the sentence added to B02: every combination of sides of every finite family of their distinctions is held by some state
inputs_revision: 2026-11-14.1 (B02 current_wording; formal_fidelity_status PROPOSED_NOT_CERTIFIED). The form
 used is the builder seat's proposal Def_APF_B02_DeclaredInput_r2_proposed, which is not a live node.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: FOUNDATION_INPUTS revision 2026-11-14.1, B02 current_wording (the author, 2026-11-14 03:04 and 03:11
 HST; installed by seat 01WrrBvu on the author's permission of 06:10 HST). Def_APF_B02_DeclaredInput_r2_
 proposed and Def_APFB02_EachTakesBothSides (seat 01WrrBvu). The world files of this seat:
 Thm_APFB06_bridge_independence_eight, Thm_APFB06_held_family_world, Thm_APFB06_held_relation_worlds,
 Thm_APFB06_subadditivity_worlds, Thm_APFB06_superadditivity_worlds.
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
statement: in each of the four worlds, every combination of sides of every finite family of the domain's
 distinctions is held by some raw state (every_combination_held), so the proposed declared form of B02 at
 revision 2026-11-14.1 holds there together with the other seven (meets_B02_r2). The bridge world has one
 distinction and two states and needed no change. The relation world and the residue world each gained a
 fourth state; the bus worlds went from four states to eight. No record, protocol, bill or cost changed.
reading: the independence results proved on these worlds stand at inputs revision 2026-11-14.1 with B02 in
 the proposed form: a held relation is not forced; family cost need not be subadditive; the whole may cost
 more than, as much as, or less than its parts; family cost need not be a count of records; the protocol A2
 selects may keep a record nothing needs.
not_claimed: that the proposed Lean form is the form the author and the auditor will adopt; independence
 from the physical inputs as the author means them; that any of these worlds is a physical context.
-/
import Definitions.Def_APF_B02_DeclaredInput_r2_proposed
import Theorems.Thm_APFB06_held_family_world
import Theorems.Thm_APFB06_subadditivity_worlds
import Theorems.Thm_APFB06_superadditivity_worlds

set_option autoImplicit false
open APFPaper1.Continuation

/-! ### The bridge world: one distinction, two states -/

namespace APFB06.BridgeWorld

theorem every_combination_held :
    APFB02.EveryCombinationHeld
      (fun (d : {f : Raw () → Bool // Delta () f}) (x : Raw ()) => d.val x) := by
  intro S v
  refine ⟨v idDist, fun e _ => ?_⟩
  obtain ⟨f, hf⟩ := e
  have hf' : f = id := hf
  subst hf'
  rfl

/-- The proposed declared form of B02 at revision 2026-11-14.1 holds in the bridge world. -/
theorem meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Bool) (Q := fun g => WordFrom Frag g)
      (P := fun g => {p : WordFrom Frag g // p ∈ protocols g}) (Record := fun _ => Unit)
      K (fun _ d => d = id) maint suff uses :=
  ⟨eight_hold.2.1, fun _ => every_combination_held⟩

end APFB06.BridgeWorld

/-! ### The relation world -/

namespace APFB06.RelationWorld

/-- The state holding a given side of dA and a given side of dR. -/
def stateOf : Bool → Bool → St
  | true, true => St.a
  | false, true => St.b
  | false, false => St.c
  | true, false => St.e

theorem dA_stateOf (x y : Bool) : dA (stateOf x y) = x := by cases x <;> cases y <;> rfl
theorem dR_stateOf (x y : Bool) : dR (stateOf x y) = y := by cases x <;> cases y <;> rfl

theorem every_combination_held :
    APFB02.EveryCombinationHeld (fun (d : {f : St → Bool // Delta () f}) (x : St) => d.val x) := by
  intro S v
  refine ⟨stateOf (v dAd) (v dRd), fun e _ => ?_⟩
  obtain ⟨f, hf⟩ := e
  rcases hf with rfl | rfl
  · exact dA_stateOf _ _
  · exact dR_stateOf _ _

/-- The proposed declared form of B02 at revision 2026-11-14.1 holds in the relation world. -/
theorem meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => St) (Q := fun _ => Bool)
      (P := fun g => {p : Bool // p ∈ protocols g}) (Record := fun _ => Bool)
      K Delta maint suff uses :=
  ⟨eight_hold.2.1, fun _ => every_combination_held⟩

end APFB06.RelationWorld

/-! ### The residue world -/

namespace APFB06.ResidueWorld

/-- The state holding a given side of dA and a given side of dB. -/
def stateOf : Bool → Bool → St
  | true, true => St.a
  | false, true => St.b
  | false, false => St.c
  | true, false => St.e

theorem dA_stateOf (x y : Bool) : dA (stateOf x y) = x := by cases x <;> cases y <;> rfl
theorem dB_stateOf (x y : Bool) : dB (stateOf x y) = y := by cases x <;> cases y <;> rfl

theorem every_combination_held :
    APFB02.EveryCombinationHeld (fun (d : {f : St → Bool // Delta () f}) (x : St) => d.val x) := by
  intro S v
  refine ⟨stateOf (v dAd) (v dBd), fun e _ => ?_⟩
  obtain ⟨f, hf⟩ := e
  rcases hf with rfl | rfl
  · exact dA_stateOf _ _
  · exact dB_stateOf _ _

/-- The proposed declared form of B02 at revision 2026-11-14.1 holds in the residue world. -/
theorem meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => St) (Q := fun _ => Pr)
      (P := fun g => {p : Pr // p ∈ protocols g}) (Record := fun _ => Rc)
      K Delta maint suff uses :=
  ⟨eight_hold.2.1, fun _ => every_combination_held⟩

end APFB06.ResidueWorld

/-! ### The bus worlds -/

namespace APFB06.BusWorld

/-- The state holding given sides of dA, dB and dR. -/
def stateOf : Bool → Bool → Bool → St
  | true, true, true => St.s0
  | true, false, false => St.s1
  | false, true, false => St.s2
  | false, false, false => St.s3
  | true, true, false => St.s4
  | true, false, true => St.s5
  | false, true, true => St.s6
  | false, false, true => St.s7

theorem dA_stateOf (x y z : Bool) : dA (stateOf x y z) = x := by
  cases x <;> cases y <;> cases z <;> rfl
theorem dB_stateOf (x y z : Bool) : dB (stateOf x y z) = y := by
  cases x <;> cases y <;> cases z <;> rfl
theorem dR_stateOf (x y z : Bool) : dR (stateOf x y z) = z := by
  cases x <;> cases y <;> cases z <;> rfl

theorem every_combination_held :
    APFB02.EveryCombinationHeld (fun (d : {f : St → Bool // Delta () f}) (x : St) => d.val x) := by
  intro S v
  refine ⟨stateOf (v dAd) (v dBd) (v dRd), fun e _ => ?_⟩
  obtain ⟨f, hf⟩ := e
  rcases hf with rfl | rfl | rfl
  · exact dA_stateOf _ _ _
  · exact dB_stateOf _ _ _
  · exact dR_stateOf _ _ _

/-- The proposed declared form of B02 at revision 2026-11-14.1 holds in every bus world. -/
theorem meets_B02_r2 (w : NNReal) :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => St) (Q := fun _ => Pr)
      (P := fun g => {p : Pr // p ∈ protocols g}) (Record := fun _ => Rc)
      K Delta maint suff uses :=
  ⟨(eight_hold w).2.1, fun _ => every_combination_held⟩

/-- The relation dR is not settled by dA and dB: at the sides where both are held true it still takes
either side. In the first version of these worlds it did not. -/
theorem relation_free_over_the_pair :
    (∃ x : St, dA x = true ∧ dB x = true ∧ dR x = true) ∧
      (∃ y : St, dA y = true ∧ dB y = true ∧ dR y = false) :=
  ⟨⟨St.s0, rfl, rfl, rfl⟩, ⟨St.s4, rfl, rfl, rfl⟩⟩

end APFB06.BusWorld

#print axioms APFB06.BridgeWorld.meets_B02_r2
#print axioms APFB06.RelationWorld.meets_B02_r2
#print axioms APFB06.ResidueWorld.meets_B02_r2
#print axioms APFB06.BusWorld.meets_B02_r2
#print axioms APFB06.BusWorld.relation_free_over_the_pair
