/-
APF Foundation Ledger — definition node DRAFT, PROPOSED FORM ONLY (session EthanBrooke-01WrrBvu, 2026-11-20;
 not gated, not reviewed, not released, not a live node)
name: APF_B07b_DeclaredInput_r2_proposed
title: The guard on B07b's declared Lean form, as a definition node: one minimum at every interface where a named predicate holds
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. FOUNDATION_INPUTS revision 2026-11-18.3, read on the build machine on
 2026-11-20 (sha256 95815d3a9ef01dd631bd52729a66a79531ff4590ed44d451be5882af20cc35b2): of B07b, the
 list of its fields, its formal_reference, and formal_form_guard_20261116 in full. That block's
 status: "AUTHOR_APPROVED_GUARD_ON_THE_DECLARED_LEAN_FORM_WORDING_UNCHANGED_INDEPENDENT_SCOPE_REVIEW_PENDING".
 Its account of the change: "A change to the declared Lean form only. The form asks for one minimum
 at every interface where a named predicate holds, in place of one minimum at every interface. With
 the predicate always true it is the present form. The original wording and the scope of B07b are
 unchanged." Its formal reference: "Proposed: APFB07b.BWUniqueMinimumWhere generic
 originalAdmissible totalCost (draft, Thm_APFB07b_unique_minimum_where_no_tie), in place of
 APFB07b.BWUniqueMinimum. Draft only; no live node carries it." Def_APF_B07b_DeclaredInput, in full.
 The pull-back seat's Thm_APFB07b_unique_minimum_where_no_tie (its header in part, its definition
 and the statements of its first four theorems), in this tree with its bytes unchanged. NOT read: the ruling records
 of 2026-11-15 that the block names.
status: PROPOSED, NOT A DECLARED FORM. Nothing rests on it. Its fidelity is not certified.
why this file: the form the inputs file names is defined in a theorem file of the pull-back seat's.
 The gate allows no definition in a theorem file, and definition nodes are this seat's to write. The
 definition here is that one, word for word, under a name of its own so that the two files can be
 imported together. Thm_APFB07b_the_guard_on_B07b_as_a_definition_node proves the two are the same
 statement. One of the two names has to go before either is a node; which is not this seat's call
 alone, since the other file is not this seat's.
statement: BWUniqueMinimumUnderGuard generic originalAdmissible totalCost says that at every interface
 where `generic` holds there is a minimum of the total cost among the admissible configurations, and
 it is the only one. What `generic` is physically is supplied and is not said.
-/
import Definitions.Def_APF_B07b_DeclaredInput

set_option autoImplicit false
namespace APFB07b

/-- B07b's declared form under the guard: one minimum at every interface where the guard holds. -/
def BWUniqueMinimumUnderGuard
    {Interface : Type*} {Configuration : Interface → Type*} (generic : Interface → Prop)
    (originalAdmissible : (i : Interface) → Configuration i → Prop)
    (totalCost : (i : Interface) → Configuration i → ℝ) : Prop :=
  ∀ i, generic i → ∃ G, IsMinimum (originalAdmissible i) (totalCost i) G ∧
    ∀ H, IsMinimum (originalAdmissible i) (totalCost i) H → H = G

end APFB07b
