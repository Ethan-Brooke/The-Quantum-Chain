/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: AshbyCybernetics.ErrorOnly.consistent_outcome_injective
title: consistent outcome injective
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Research Archive record of the same name (created 2026-09-13), statement taken unchanged. The archive
 export carries no proof; this proof was written in this session. W. R. Ashby, An Introduction to Cybernetics,
 static outcome-only regulation.
consumes_inputs: none. A tool on a supplied table.
statement: for a table whose every fixed-response column is injective, and maps k and e with
 e d = T d (k (e d)) for every d, the outcome map e is injective.
-/
import Definitions.Def_AshbyCybernetics_Regulation
set_option autoImplicit false
open AshbyCybernetics
theorem AshbyCybernetics.ErrorOnly.consistent_outcome_injective {D R E : Type*}
    (T : D → R → E) (hT : ColumnInjective T)
    (k : E → R) (e : D → E)
    (hcons : ∀ d, e d = T d (k (e d))) :
    Function.Injective e := by
  intro d1 d2 h
  have hEq : (fun d => T d (k (e d1))) d1 = (fun d => T d (k (e d1))) d2 := by
    show T d1 (k (e d1)) = T d2 (k (e d1))
    calc T d1 (k (e d1)) = e d1 := (hcons d1).symm
      _ = e d2 := h
      _ = T d2 (k (e d2)) := hcons d2
      _ = T d2 (k (e d1)) := by rw [h]
  exact hT (k (e d1)) hEq
