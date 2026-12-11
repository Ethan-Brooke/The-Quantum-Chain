/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_r2_carries_first_sentence
title: B02 with its added sentence gives B02 as it stood, so every result proved from the earlier form holds from the revised one
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF Reconstruction Spine/FOUNDATION_INPUTS.json; revision 2026-11-14.1; declared input B02, original_wording
 and current_wording. Def_APF_B02_DeclaredInput (the live form, node 2d6854de-b2dd-4db3-8be5-57bbbb64efb6),
 Def_APF_B02_DeclaredInput_r2_init_proposed, Def_APF_B02_DeclaredInput_r2_whole_proposed. The last statement
 repeats the live theorem APFB02.per_distinction_nonvacuity (node d2a73d60-6aa6-40c9-bc2d-bc36c5ba0f6e) with
 the revised form as its hypothesis.
consumes_inputs: B02 in its proposed revised forms, as a hypothesis. No other input.
statement: (APFB02.first_sentence_of_r2_init, APFB02.first_sentence_of_r2_whole) each proposed revised form of
 B02 implies the live form. (APFB02.r2_whole_iff_r2_init) the two proposed revised forms are equivalent.
 (APFB02.per_distinction_nonvacuity_at_r2) under the revised form every distinction separates two raw inputs
 with different continuation profiles and has a realizing protocol.
reading: the amendment of 2026-11-14 added a sentence to B02 and changed nothing else in the inputs. So a
 theorem that takes the earlier declared forms as hypotheses is a theorem of the revised inputs with no change
 to its proof: its B02 hypothesis is supplied by the first statement here. What changes for such a node is the
 revision it names, not its mathematics.
not_claimed: that either revised form is the installed declared form of B02; that any live node has been
 re-pinned; anything about supplied worlds, which are not theorems from the inputs and are checked one by one
 in Thm_APFB02_r2_checks.
-/
import Definitions.Def_APF_B02_DeclaredInput_r2_init_proposed
import Definitions.Def_APF_B02_DeclaredInput_r2_whole_proposed

set_option autoImplicit false

universe uG uX uQ uP uR

namespace APFB02

theorem first_sentence_of_r2_init
    {Context : Type uG} {X : Context → Type uX} {Q : Context → Type uQ}
    {P : Context → Type uP} {Record : Context → Type uR}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop)
    (h : B02SourceMeaning_r2_init Cont Delta maintained sufficient usesToRealize) :
    B02SourceMeaning Cont Delta maintained sufficient usesToRealize :=
  h.1

theorem r2_whole_iff_r2_init
    {Context : Type uG} {X : Context → Type uX} {Q : Context → Type uQ}
    {P : Context → Type uP} {Record : Context → Type uR}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop) :
    B02SourceMeaning_r2_whole Cont Delta maintained sufficient usesToRealize ↔
      B02SourceMeaning_r2_init Cont Delta maintained sufficient usesToRealize :=
  ⟨fun h => ⟨h.1, fun g l v => h.2 g l v⟩, fun h => ⟨h.1, fun g l v => h.2 g l v⟩⟩

theorem first_sentence_of_r2_whole
    {Context : Type uG} {X : Context → Type uX} {Q : Context → Type uQ}
    {P : Context → Type uP} {Record : Context → Type uR}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop)
    (h : B02SourceMeaning_r2_whole Cont Delta maintained sufficient usesToRealize) :
    B02SourceMeaning Cont Delta maintained sufficient usesToRealize :=
  h.1

theorem per_distinction_nonvacuity_at_r2
    {Context : Type uG} {X : Context → Type uX} {Q : Context → Type uQ}
    {P : Context → Type uP} {Record : Context → Type uR}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop)
    (hB02 : B02SourceMeaning_r2_init Cont Delta maintained sufficient usesToRealize)
    (g : Context) (d : {f : X g → Bool // Delta g f}) :
    ∃ x y : X g, d.val x ≠ d.val y ∧ Cont g x ≠ Cont g y ∧
      ∃ (p : P g) (sigma : Record g → Prop),
        (∀ r, sigma r → maintained g p r) ∧
        sufficient g p sigma d ∧ usesToRealize g p d sigma := by
  obtain ⟨hdesc, ⟨x, y, hxy⟩, hreal⟩ :=
    first_sentence_of_r2_init Cont Delta maintained sufficient usesToRealize hB02 g d
  exact ⟨x, y, hxy, fun hC => hxy (hdesc x y hC), hreal⟩

end APFB02
