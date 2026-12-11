/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-21; not gated, not reviewed,
 not released). A REFERENCE RECORD: supplied worlds, not for the Foundation mission.
name: APFB02_the_amended_B02_on_the_supplied_worlds_C_meets_it_and_T_meets_B02_as_it_stood_and_fails_it
title: The declared form of B02 with its second sentence, tested on supplied worlds: it is this seat's proposed form of 2026-11-14; World C meets it; World T meets B02 as it stood and fails it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF Reconstruction Spine/FOUNDATION_INPUTS.json; revision 2026-11-20.2; SHA-256
 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252; declared input B02, current_wording,
 through the intake candidate Def_APF_B02_DeclaredInput_r2 (APFB02.AmendedB02_20261114), of which
 Definitions/Def_APF_B02_DeclaredInput_r2.lean in this tree is a copy, byte for byte. This seat's
 Thm_APFB02_r2_checks and Thm_APFB02_r2_list_form of 2026-11-14 (Worlds C and T; the list form of the
 sentence), which name inputs revision 2026-11-14.1; B02's wording is unchanged since that revision.
consumes_inputs: none as hypotheses. The declared form is PROVED or REFUTED of supplied data, which
 certifies nothing about the physical inputs.
statement: (APFB02.amendedB02_iff_the_proposed_form) For any parameters, the intake candidate
 APFB02.AmendedB02_20261114 holds exactly when this seat's proposed form APFB02.B02SourceMeaning_r2 does:
 the live form of B02 together with APFB02.EveryCombinationHeld of the domain. That proposed form is the
 one the inputs file names for the sentence.
 (world_C_meets_the_amended_B02) World C, one context with four raw states and two distinctions, meets the
 intake candidate.
 (world_T_meets_B02_as_it_stood) World T, one context with three raw states and two distinctions, meets
 the live declared form of B02.
 (world_T_fails_the_amended_B02) World T fails the intake candidate.
reading: World C shows the form can hold; by world_C_eight_hold it holds there together with the eight
 declared forms as they stood at revision 2026-10-04.1. World T shows the second sentence is not given by
 the first: the live form holds there and the amended form does not. Both are as the inputs file's
 independence_record for the amendment says of the proposed form, now said of the form as it would be
 registered.
standing: a DRAFT. Supplied worlds are this seat's constructions. Standing rule 11 keeps countermodels in
 reference missions.
not_claimed: that B02 holds of any physical context; that the intake candidate is certified, gated or
 registered; that World C or World T meets the inputs at revision 2026-11-20.2 (each was built against
 the declared forms at revision 2026-10-04.1, and B06 has changed since).
-/
import Definitions.Def_APF_B02_DeclaredInput_r2
import Theorems.Thm_APFB02_r2_checks
import Theorems.Thm_APFB02_r2_list_form

set_option autoImplicit false

theorem APFB02.amendedB02_iff_the_proposed_form {Context : Type*} {X Q P Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop) :
    APFB02.AmendedB02_20261114 Cont Delta maintained sufficient usesToRealize ↔
      APFB02.B02SourceMeaning_r2 Cont Delta maintained sufficient usesToRealize :=
  ⟨fun h => ⟨h.1, fun g => (APFB02.everyCombinationHeld_iff_list _).mpr (h.2 g)⟩,
    fun h => ⟨h.1, fun g => (APFB02.everyCombinationHeld_iff_list _).mp (h.2 g)⟩⟩

namespace APFPaper5.Worlds

theorem world_C_meets_the_amended_B02 :
    APFB02.AmendedB02_20261114 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contC) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  (APFB02.amendedB02_iff_the_proposed_form _ _ _ _ _).mpr world_C_meets_B02_r2

theorem world_T_meets_B02_as_it_stood :
    APFB02.B02SourceMeaning (Context := Unit) (X := fun _ => Fin 3) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contT) (fun _ d => d = dLow ∨ d = dHigh) maint3 suff3 uses3 :=
  world_T_eight_hold.2.1

theorem world_T_fails_the_amended_B02 :
    ¬ APFB02.AmendedB02_20261114 (Context := Unit) (X := fun _ => Fin 3) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contT) (fun _ d => d = dLow ∨ d = dHigh) maint3 suff3 uses3 := fun h =>
  world_T_fails_B02_r2 ((APFB02.amendedB02_iff_the_proposed_form _ _ _ _ _).mp h)

end APFPaper5.Worlds
