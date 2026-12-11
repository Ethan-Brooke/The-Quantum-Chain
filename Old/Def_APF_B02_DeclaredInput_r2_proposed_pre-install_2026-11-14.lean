/-
APF Foundation Ledger — definition node DRAFT, PROPOSED FORM ONLY (session EthanBrooke-01WrrBvu, 2026-11-14;
 not gated, not reviewed, not released, not a live node)
name: APF_B02_DeclaredInput_r2_proposed
title: Proposed declared form of B02 with the sentence the author directed to be added: every combination of sides of every finite family of distinctions is held by some potential state
inputs_revision: 2026-10-04.1 (the installed revision; the sentence is NOT in it)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-14 03:04 HST ("every combination of sides of every finite family is held - this is
 good can we use it") and 03:11 HST ("Add it to b02"). Def_APF_B02_DeclaredInput (the live declared form,
 unchanged and imported). Def_APFB02_EachTakesBothSides.
standing: a PROPOSAL for the owning seats and the author. The live declared form of B02 is
 APFB02.B02SourceMeaning and is not changed by this file. Standing rule 2: no one but the author edits
 FOUNDATION_INPUTS; this file edits nothing.
statement: B02SourceMeaning_r2 is the live form together with: in every context, every combination of sides
 of every finite family of the distinctions of the domain is held by some raw state.
fidelity exposure: the added clause is said of the domain as a list of distinctions, each once. If the domain
 held a distinction together with a reading made from it or from others, the clause would fail.
-/
import Definitions.Def_APF_B02_DeclaredInput
import Definitions.Def_APFB02_EachTakesBothSides

set_option autoImplicit false
namespace APFB02

/-- The live declared form of B02 together with the proposed added sentence. -/
def B02SourceMeaning_r2 {Context : Type*} {X Q P Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop) : Prop :=
  B02SourceMeaning Cont Delta maintained sufficient usesToRealize ∧
  ∀ g : Context,
    EveryCombinationHeld (fun (d : {f : X g → Bool // Delta g f}) (x : X g) => d.val x)

end APFB02
