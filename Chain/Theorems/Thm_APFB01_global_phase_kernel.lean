/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFB01_global_phase_kernel
title: On two held components, under B01, the common turn changes no physical fact
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33:1808-1823, Global-phase kernel theorem ("the common held orientation is
 faithful in Held but is killed by the record functor"). FOUNDATION_INPUTS B01 in its designated descent form.
 Thm_APFPaper5_K3_two_components (commonTurn_unseen); Thm_APFB01_unseen_turn.
consumes_inputs: B01, as the hypothesis that the fact in question descends to the quotient by record profile.
 CONDITIONAL INSTANCE in a supplied model whose continuation profile is its four records.
statement: (recordProfile_commonTurn) a common turn by a unit pair leaves the record profile unchanged.
 (APFB01.common_turn_changes_no_fact) so every fact that descends holds after the common turn exactly when it
 held before.
not_claimed: that the common turn is the identity on held states. It is not: it moves the state. This is the
 Supplement's point that the record functor is not faithful.
-/
import Definitions.Def_APFPaper5_K3_RecordProfile
import Theorems.Thm_APFPaper5_K3_two_components
import Theorems.Thm_APFB01_unseen_turn

set_option autoImplicit false
open APFPaper5.K3

theorem APFPaper5.K3.recordProfile_commonTurn (c s : ℝ) (hcs : c * c + s * s = 1) (h : Held2) :
    recordProfile (commonTurn c s h) = recordProfile h := by
  obtain ⟨hA, hB, hS, hQ⟩ := commonTurn_unseen c s hcs h
  funext t
  unfold recordProfile
  rw [hA, hB, hS, hQ]

theorem APFB01.common_turn_changes_no_fact (c s : ℝ) (hcs : c * c + s * s = 1)
    (fact : Held2 → Prop) (hd : APFB01.Descends recordProfile fact) (h : Held2) :
    fact (commonTurn c s h) ↔ fact h :=
  APFB01.unseen_turn_changes_no_fact recordProfile (commonTurn c s)
    (recordProfile_commonTurn c s hcs) fact hd h
