/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_r2_list_form
title: The list form of the sentence added to B02 is equivalent to the finite-set form
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF Reconstruction Spine/FOUNDATION_INPUTS.json; revision 2026-11-14.1; declared input B02,
 current_wording, second sentence. Def_APF_B02_r2_clause_init_proposed. Def_APFB02_EachTakesBothSides.
consumes_inputs: none as hypotheses. Ordinary mathematics on the two definitions.
statement: (APFB02.everyCombinationHeld_iff_list) every combination of sides of every finite set of the
 distinctions is held exactly when every combination of sides of every finite list of them is held.
 (APFB02.r2_iff_r2_init) the two proposed declared forms of B02 are equivalent.
not_claimed: that either form is the installed declared form of B02; both are proposals.
-/
import Definitions.Def_APF_B02_DeclaredInput_r2_init_proposed
import Definitions.Def_APF_B02_DeclaredInput_r2_proposed
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

theorem APFB02.everyCombinationHeld_iff_list {X D : Type*} (reads : D → X → Bool) :
    APFB02.EveryCombinationHeld reads ↔ APFB02.EveryCombinationHeldList reads := by
  constructor
  · intro h l v
    classical
    obtain ⟨x, hx⟩ := h l.toFinset v
    exact ⟨x, fun e he => hx e (List.mem_toFinset.mpr he)⟩
  · intro h S v
    obtain ⟨x, hx⟩ := h S.toList v
    exact ⟨x, fun e he => hx e (Finset.mem_toList.mpr he)⟩

theorem APFB02.r2_iff_r2_init {Context : Type*} {X Q P Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop) :
    APFB02.B02SourceMeaning_r2 Cont Delta maintained sufficient usesToRealize ↔
      APFB02.B02SourceMeaning_r2_init Cont Delta maintained sufficient usesToRealize :=
  ⟨fun h => ⟨h.1, fun g => (APFB02.everyCombinationHeld_iff_list _).mp (h.2 g)⟩,
    fun h => ⟨h.1, fun g => (APFB02.everyCombinationHeld_iff_list _).mpr (h.2 g)⟩⟩
