/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: AshbyCybernetics.ErrorOnly.card_disturbance_le_acceptable
title: card disturbance le acceptable
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Research Archive record of the same name (created 2026-09-13), statement taken unchanged. The archive
 export carries no proof; this proof was written in this session.
consumes_inputs: none. A tool on a supplied table. This is requisite variety in its outcome-only form.
statement: under the same consistency and column injectivity, if D is finite and every outcome e d lies in a
 finite set A, then the number of disturbances is at most the number of acceptable outcomes.
-/
import Definitions.Def_AshbyCybernetics_Regulation
import Theorems.Thm_AshbyCybernetics_ErrorOnly_consistent_outcome_injective
import Mathlib.Data.Fintype.Card
set_option autoImplicit false
open AshbyCybernetics AshbyCybernetics.ErrorOnly
theorem AshbyCybernetics.ErrorOnly.card_disturbance_le_acceptable {D R E : Type*} [Fintype D]
    (T : D → R → E) (hT : ColumnInjective T)
    (k : E → R) (e : D → E)
    (hcons : ∀ d, e d = T d (k (e d)))
    (A : Finset E) (hA : ∀ d, e d ∈ A) :
    Fintype.card D ≤ A.card := by
  classical
  have hinj := consistent_outcome_injective T hT k e hcons
  calc Fintype.card D = (Finset.univ : Finset D).card := Finset.card_univ.symm
    _ = (Finset.univ.image e).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ A.card := Finset.card_le_card (by
        intro x hx
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
        exact hA d)
