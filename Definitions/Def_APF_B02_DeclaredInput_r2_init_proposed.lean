/-
APF Foundation Ledger — definition node DRAFT, PROPOSED FORM ONLY (session EthanBrooke-01WrrBvu, 2026-11-14;
 not gated, not reviewed, not released, not a live node)
name: APF_B02_DeclaredInput_r2_init_proposed
title: Proposed declared form of B02 at inputs revision 2026-11-14.1, importing only Init
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF Reconstruction Spine/FOUNDATION_INPUTS.json; revision 2026-11-14.1; SHA-256
 c0fbd55c797afd5a342a5362ceb2cb79efb13186edd487205ef04c5eaa26ffbd; declared input B02, current_wording: "A
 distinction is a finite, enforceable separator of continuation profiles. Every combination of sides of every
 finite family of distinctions is held by some potential state."
standing: a PROPOSAL for the publishing seat and the author. The live declared form
 (APFB02.B02SourceMeaning, node 2d6854de-b2dd-4db3-8be5-57bbbb64efb6) is imported and not changed.
statement: B02SourceMeaning_r2_init is the live form together with: in every context, every combination of
 sides of every finite list of the distinctions of the domain is held by some raw state.
fidelity exposure: the second conjunct is said of the domain as the distinctions themselves, each once.
-/
import Definitions.Def_APF_B02_DeclaredInput
import Definitions.Def_APF_B02_r2_clause_init_proposed

set_option autoImplicit false
universe uG uX uQ uP uR
namespace APFB02

/-- The live declared form of B02 together with the sentence added at revision 2026-11-14.1. -/
def B02SourceMeaning_r2_init
    {Context : Type uG} {X : Context → Type uX} {Q : Context → Type uQ}
    {P : Context → Type uP} {Record : Context → Type uR}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop) : Prop :=
  B02SourceMeaning Cont Delta maintained sufficient usesToRealize ∧
  ∀ g : Context,
    EveryCombinationHeldList (fun (d : {f : X g → Bool // Delta g f}) (x : X g) => d.val x)

end APFB02
