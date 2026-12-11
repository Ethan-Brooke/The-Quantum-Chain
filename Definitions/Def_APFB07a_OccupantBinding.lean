/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFB07a_OccupantBinding
title: The protocol binding of A2 taken at an occupant: the admissible protocols are those in the occupant's continuation class that serve its whole family at a bill no greater than the capacity
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's rulings of 2026-11-13: 16:14 HST (the protocol binding affirmed; the realization is the
 occupant's alignment as determined by the protocol), 16:23 HST ("Protocols can only be instantiated or held
 by the occupant"), 16:27 and 16:29 HST (a step is taken when the budget allows and A2 selects it; this is
 what a continuation profile is). Def_APFB07a_ProtocolBinding. FOUNDATION_INPUTS B06, B07a in declared form.
standing: a refinement of the affirmed protocol binding, put to the author. It adds one clause to the
 admissible domain: the protocol is in the continuation class of the occupant's raw state.
statement: occupantAdmissible o x p says that p is admitted at the raw state x, serves every member of the
 family the alignment o carries, and bills at most the capacity. An interface is an alignment together with
 a raw state of its carrier.
-/
import Definitions.Def_APF_B06_DeclaredInput
import Definitions.Def_APFB07a_ProtocolBinding

set_option autoImplicit false
namespace APFB07a

/-- Admitted at the occupant's raw state, serving its whole family, at a bill no greater than capacity. -/
def occupantAdmissible {Raw FullProcess Resource Record : Type*} (Cont : Raw → FullProcess → Prop)
    (Dset : Set (APFB01.PhysicalState Cont → Bool)) (protocols : Set FullProcess)
    (wholeResource : {p // p ∈ protocols} → Resource) (calibration : Resource → NNReal)
    (maintained : {p // p ∈ protocols} → Set Record)
    (sufficient : {p // p ∈ protocols} → Set Record → APFB06.Task Cont Dset → Prop)
    (usesToRealize : {p // p ∈ protocols} → APFB06.Task Cont Dset → Set Record → Prop)
    (C : ℝ) (o : APFB06.OriginalAlignment Cont Dset) (x : Raw) (p : {p // p ∈ protocols}) : Prop :=
  Cont x p.val ∧ Serves maintained sufficient usesToRealize o.carried p ∧
    protocolBill wholeResource calibration p ≤ C

end APFB07a
