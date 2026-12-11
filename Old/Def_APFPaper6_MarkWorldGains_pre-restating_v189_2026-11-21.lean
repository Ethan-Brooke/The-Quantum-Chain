/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_MarkWorldGains
title: The states a gain can leave, taken as the configurations of an interface, at the place with three marks; and a raw state from which both sides of a mark can be gained
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The pull-back seat's
 Thm_APFB06_two_sided_world_meets_the_forms_and_the_scoped_reading (pass 134, not bundled), its section
 "B07b where two sides can be gained", read on the build machine: this file follows its binding, which
 that seat marks as its own and not the source's binding of B07b. This seat's Def_APFPaper6_MarkAndMaking
 and Def_APF_B01_DeclaredInput.
status: SUPPLIED. The binding is not the source's binding of B07b.
statement: gainable says a configuration of the interface (a context and a raw state) is the physical
 class of a state that a gain of the context's mark can leave from that raw state. startBoth is a raw
 state with nothing recorded and a number with a part on each heading of the present axis.
-/
import Definitions.Def_APFPaper6_MarkAndMaking
import Definitions.Def_APF_B01_DeclaredInput

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- The states a gain of the context's mark can leave from a raw state, taken as the configurations of
an interface. An interface is a context and a raw state. -/
def gainable : (i : Fin 3 × St) → APFB01.PhysicalState (InClass i.1) → Prop := fun i c =>
  ∃ s : Bool, SideOpen s i.2.2 ∧ c = APFB01.physicalClass (InClass i.1) (made i.1 s i.2)

/-- A raw state with nothing recorded and a number with a part on each heading of the present axis. -/
def startBoth : St := ((fun _ => false), ⟨1, 0, 1, 0⟩)

end APFPaper6.MarkWorld
