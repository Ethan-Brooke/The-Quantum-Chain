/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K3_RecordProfile
title: The record profile of two held components: the four records taken together
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: as Def_APFPaper5_K3_TwoComponents; FOUNDATION_INPUTS B01 (a physical object is its admissible
 continuation profile).
standing: part of the supplied MODEL. It takes the continuation profile of a state to be its four records.
 That the records exhaust the profile is the model's choice, not a ledger fact.
statement: recordProfile h t says that t is the tuple (recA h, recB h, recSum h, recQuarter h).
-/
import Definitions.Def_APFPaper5_K3_TwoComponents

set_option autoImplicit false
namespace APFPaper5.K3

/-- The four records of a state, as a profile. -/
def recordProfile (h : Held2) (t : ℝ × ℝ × ℝ × ℝ) : Prop :=
  t = (recA h, recB h, recSum h, recQuarter h)

end APFPaper5.K3
