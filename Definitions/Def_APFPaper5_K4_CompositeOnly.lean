/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K4_CompositeOnly
title: Held states with no rate, and the joint reading that the parts' records cannot build without one
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33:2221-2234 (Q4D: parameter counting is "a necessary check of local tomography
 ... not ... the field selection proof"). Codebank quantum_admissibility.py (check_T_field_selection_complex:
 the composite accounting defect, under the regime "no hidden composite-only record directions"),
 composite_only_direction.py (the surplus identified, with a witness pair), closed_world_completeness.py.
standing: part of the supplied MODEL of composition.
statement: RateFree h says both rates of h are zero. compositeOnly is the set of weights that reads the
 cross term of AA' with BB' minus the cross term of AB' with BA'.
-/
import Definitions.Def_APFPaper5_K4_JointCarrier

set_option autoImplicit false
namespace APFPaper5.K4

open APFPaper5.K3

/-- Both rates are zero. -/
def RateFree (h : Held2) : Prop := h.a2 = 0 ∧ h.b2 = 0

/-- The cross term of AA' with BB' minus the cross term of AB' with BA'. -/
def compositeOnly : RecordWeights := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0⟩

end APFPaper5.K4
