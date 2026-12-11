/-
APF Foundation Ledger — definition node DRAFT, PROPOSED FORM ONLY (session EthanBrooke-01WrrBvu, 2026-11-14;
 not gated, not reviewed, not released, not a live node)
name: APF_B02_DeclaredInput_r3_proposed
title: The proposed form of B02 with its list complete, written on the finite-set form used by this seat's theorems
inputs_revision: 2026-11-14.1
proposed_for_inputs_revision: 2026-11-14.2 (NOT INSTALLED)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: as Def_APF_B02_DeclaredInput_r3_whole_proposed. FOUNDATION_INPUTS.json revision 2026-11-14.1, B02; the
 wording is not changed by this proposal.
standing: a PROPOSAL. A working form for this seat's draft theorems, proved equivalent to the Init-only form
 in Thm_APFB02_r3_carries_r2 (APFB02.r3_whole_iff_r3). Not a node.
statement: B02SourceMeaning_r3 is B02SourceMeaning_r2 together with: in every context, the distinctions of
 the domain tell the raw states apart (APFB02.ToldApart).
-/
import Definitions.Def_APF_B02_DeclaredInput_r2_proposed
import Definitions.Def_APFB02_ToldApart

set_option autoImplicit false
namespace APFB02

/-- The form of revision 2026-11-14.1 together with completeness of the list of distinctions. -/
def B02SourceMeaning_r3 {Context : Type*} {X Q P Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop) : Prop :=
  B02SourceMeaning_r2 Cont Delta maintained sufficient usesToRealize ∧
  ∀ g : Context,
    ToldApart (Cont g) (fun (d : {f : X g → Bool // Delta g f}) (x : X g) => d.val x)

end APFB02
