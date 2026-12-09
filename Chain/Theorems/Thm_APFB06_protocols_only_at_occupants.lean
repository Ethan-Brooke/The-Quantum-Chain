/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFB06_protocols_only_at_occupants
title: If a protocol that serves a family is admitted only at states that hold the family, then A2 at the protocol binding gives B06's declared form with the occupant found, not supplied; and wherever the protocol can be taken again the family is still held
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statement of 2026-11-13 16:23 HST ("Protocols can only be instantiated or held by the
 occupant"). FOUNDATION_INPUTS B06 and B07a in declared form. Def_APFB07a_ProtocolBinding.
 Thm_APFB06_occupant_alignment_holds, whose hypothesis hstart this node replaces.
consumes_inputs: A2 in declared form at the protocol binding, in the first theorem; B06's declared form is
 its CONCLUSION. The formal fidelity of A2 is NOT CERTIFIED.
statement: hocc is the author's statement in ledger terms: if a protocol serves a family and is admitted at
 a raw state, the physical object of that state holds every distinction of the family.
 (APFB06.amended_of_A2_and_occupant_only) A2 at the protocol binding; hocc; and for each family the realized
 protocol is admitted at some raw state (hinst). Then for every nonempty task family the amended B06 holds
 at the extensional joint class, with the actual alignment sitting at the object of a raw state where the
 realized protocol is admitted. The occupant is found from the protocol; no occupant map is supplied and
 nothing says in advance where the protocol starts.
 (APFB06.family_still_held_where_protocol_goes_on) under hocc, if after a process the protocol is admitted
 again, the state after it still holds every distinction of the family.
reading: "starts at the occupant" follows from the author's statement. "Still drawn afterward" follows from
 it together with "can be taken again".
not_claimed: hocc itself (in World U the protocol word is admitted at a state that is not the occupant:
 APFPaper5.Worlds.world_U_hold_not_undone); that the realized protocol is admitted anywhere (hinst); that it
 can be taken again; any identification of B06's tasks with the raw distinctions of B02, B03 and B05.
-/
import Definitions.Def_APF_B06_DeclaredInput
import Definitions.Def_APFB07a_ProtocolBinding

set_option autoImplicit false

theorem APFB06.amended_of_A2_and_occupant_only
    {Raw FullProcess Resource Record : Type*} (Cont : Raw → FullProcess → Prop)
    (Dset : Set (APFB01.PhysicalState Cont → Bool)) (protocols : Set FullProcess)
    (wholeResource : {p // p ∈ protocols} → Resource) (calibration : Resource → NNReal)
    (maintained : {p // p ∈ protocols} → Set Record)
    (sufficient : {p // p ∈ protocols} → Set Record → APFB06.Task Cont Dset → Prop)
    (usesToRealize : {p // p ∈ protocols} → APFB06.Task Cont Dset → Set Record → Prop)
    (C : NNReal) (realized : Finset (APFB06.Task Cont Dset) → {p // p ∈ protocols})
    (hA2 : APFB07a.A2Selection (Interface := Finset (APFB06.Task Cont Dset))
      (Configuration := fun _ => {p // p ∈ protocols})
      (fun S p => APFB07a.protocolAdmissible wholeResource calibration maintained sufficient
        usesToRealize (C : ℝ) S p)
      (fun _ p => APFB07a.protocolBill wholeResource calibration p) realized)
    (hocc : ∀ (S : Finset (APFB06.Task Cont Dset)) (p : {p // p ∈ protocols}) (x : Raw),
      APFB07a.Serves maintained sufficient usesToRealize S p → Cont x p.val →
        ∀ d ∈ S, d.val (APFB01.physicalClass Cont x) = true)
    (hinst : ∀ S : Finset (APFB06.Task Cont Dset), ∃ x : Raw, Cont x (realized S).val)
    (S : Finset (APFB06.Task Cont Dset)) (hS : S.Nonempty) :
    ∃ actualJoint : Set (Sigma fun _ : Unit => APFB06.OriginalAlignment Cont Dset),
      (∀ o ∈ actualJoint, ∃ x : Raw, o.2.carrier = APFB01.physicalClass Cont x ∧
        Cont x (realized o.2.carried).val) ∧
      APFB06.AmendedB06_20260914 (Context := Unit) (Raw := fun _ => Raw)
        (FullProcess := fun _ => FullProcess) (Resource := fun _ => Resource)
        (fun _ => Cont) (fun _ => Dset) (fun _ => protocols)
        (fun _ T => {p | APFB07a.Serves maintained sufficient usesToRealize T p})
        (fun _ => wholeResource) (fun _ => calibration) (fun _ => C) actualJoint := by
  obtain ⟨⟨hserve, hC⟩, _⟩ := hA2 S
  have hC' : ((calibration (wholeResource (realized S)) : NNReal) : ℝ) ≤ ((C : NNReal) : ℝ) := hC
  obtain ⟨x, hx⟩ := hinst S
  refine ⟨{⟨(), ⟨APFB01.physicalClass Cont x, S, hocc S (realized S) x hserve hx⟩⟩}, ?_,
    ⟨(), ⟨APFB01.physicalClass Cont x, S, hocc S (realized S) x hserve hx⟩⟩,
    Set.mem_singleton _, hS, ?_, realized S, hserve, x, hx⟩
  · intro o' ho'
    rw [Set.mem_singleton_iff.mp ho']
    exact ⟨x, rfl, hx⟩
  · refine le_trans (sInf_le ⟨realized S, hserve, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hC')

theorem APFB06.family_still_held_where_protocol_goes_on
    {Raw FullProcess Record : Type*} (Cont : Raw → FullProcess → Prop)
    (Dset : Set (APFB01.PhysicalState Cont → Bool)) (protocols : Set FullProcess)
    (maintained : {p // p ∈ protocols} → Set Record)
    (sufficient : {p // p ∈ protocols} → Set Record → APFB06.Task Cont Dset → Prop)
    (usesToRealize : {p // p ∈ protocols} → APFB06.Task Cont Dset → Set Record → Prop)
    (hocc : ∀ (S : Finset (APFB06.Task Cont Dset)) (p : {p // p ∈ protocols}) (x : Raw),
      APFB07a.Serves maintained sufficient usesToRealize S p → Cont x p.val →
        ∀ d ∈ S, d.val (APFB01.physicalClass Cont x) = true)
    (after : Raw → FullProcess → Raw) (S : Finset (APFB06.Task Cont Dset))
    (p : {p // p ∈ protocols}) (hp : APFB07a.Serves maintained sufficient usesToRealize S p)
    (x : Raw) (u : FullProcess) (hagain : Cont (after x u) p.val) :
    ∀ d ∈ S, d.val (APFB01.physicalClass Cont (after x u)) = true :=
  hocc S p (after x u) hp hagain
