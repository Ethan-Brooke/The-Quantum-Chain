/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_TheStillWorldGains
title: The words of the mark world that gain a side after turns, on the still world
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 14:55 Pacific: "File this as the close-out plan and start"; the plan
 (Amendment F, item 1), the from-the-inputs check as put to him at 11:57 and in this seat's advice on the point of
 order: re-run the world where nothing moves against inputs revision 2026-11-20.2. FOUNDATION_INPUTS at
 2026-11-20.2 (sha256 05c831bf...), its six commitments. The mark world of Paper 6 and its files of passes 95 to 99,
 from which this file is made.
status: SUPPLIED definitions: the mark world with every fragment leaving the state as it was. Nothing is derived from
 the inputs.
statement: in words.
 1. Every definition of Def_APFPaper6_MarkWorldGains, word for word, in namespace APFOne.StillWorld.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheStillWorldTheMarkWorldWithEveryFragmentLeavingTheStateAsItWas
import Definitions.Def_APF_B01_DeclaredInput

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne.StillWorld

/-- The states a gain of the context's mark can leave from a raw state, taken as the configurations of
an interface. An interface is a context and a raw state. -/
def gainable : (i : Fin 3 × St) → APFB01.PhysicalState (InClass i.1) → Prop := fun i c =>
  ∃ s : Bool, SideOpen s i.2.2 ∧ c = APFB01.physicalClass (InClass i.1) (made i.1 s i.2)

/-- A raw state with nothing recorded and a number with a part on each heading of the present axis. -/
def startBoth : St := ((fun _ => false), ⟨1, 0, 1, 0⟩)

end APFOne.StillWorld
