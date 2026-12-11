/-
APF Foundation Ledger — definition node DRAFT, PROPOSED FORM ONLY (session EthanBrooke-01WrrBvu, 2026-11-14;
 not gated, not reviewed, not released, not a live node)
name: APF_B02_r2_clause_init_proposed
title: The sentence added to B02 at inputs revision 2026-11-14.1, written with lists so that it needs only Init
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF Reconstruction Spine/FOUNDATION_INPUTS.json; revision 2026-11-14.1; SHA-256
 c0fbd55c797afd5a342a5362ceb2cb79efb13186edd487205ef04c5eaa26ffbd; declared input B02, current_wording, second
 sentence: "Every combination of sides of every finite family of distinctions is held by some potential
 state."
standing: a PROPOSAL for the publishing seat and the author. The live declared form of B02
 (APFB02.B02SourceMeaning, node 2d6854de-b2dd-4db3-8be5-57bbbb64efb6) imports only Init; this form of the new
 sentence does too.
statement: EveryCombinationHeldList reads says: for every finite list of the distinctions and every assignment
 of a side to each distinction, some state holds each listed distinction on its assigned side. The assignment
 is made to distinctions, not to places in the list, so a distinction listed twice asks nothing more.
fidelity exposure: said of the domain as the distinctions themselves, each once. A reading made from
 distinctions, placed in the domain beside them, would make the sentence false.
-/
import Init

set_option autoImplicit false
universe uX uD
namespace APFB02

/-- Every combination of sides of every finite list of the distinctions is held by some state. -/
def EveryCombinationHeldList {X : Type uX} {D : Type uD} (reads : D → X → Bool) : Prop :=
  ∀ (l : List D) (v : D → Bool), ∃ x : X, ∀ e ∈ l, reads e x = v e

end APFB02
