/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_told_apart_consistent
title: World C meets the eight declared forms, B02's added sentence and "a region's distinctions tell its states apart" together
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
revision_note: EightHoldOn4 is built from the declared Lean forms as they stood at inputs revision 2026-10-04.1.
 The sentence added to B02 at revision 2026-11-14.1 is stated beside it, in the proposed form
 APFB02.B02SourceMeaning_r2.
source: the author, 2026-11-14 03:12 HST ("region's distinctions tell its states apart. It's true.");
 FOUNDATION_INPUTS.json revision 2026-11-14.1, declared input B02. Def_APFB02_ToldApart,
 Thm_APFPaper5_Worlds_free_pair, Thm_APFB02_r2_checks.
consumes_inputs: none as hypotheses. Declared forms, the proposed form of B02 and the named clause are PROVED of
 supplied data, which certifies nothing about the physical inputs.
statement: (world_C_reads_tell_apart) two raw states of World C that dA and dB read alike are the same raw
 state. (world_C_told_apart) World C meets the named clause APFB02.ToldApart. (world_C_meets_all_three) World C
 meets the eight declared forms, the proposed revised form of B02 and the named clause.
reading: "a region's distinctions tell its states apart" is not derivable from the eight with the added
 sentence (World N, Thm_APFB02_told_apart), and it is consistent with them (this file). So it could be added
 without contradiction; whether it is added is the author's decision. It is NOT in the inputs at revision
 2026-11-14.1.
not_claimed: that World C is a physical context; that the clause is an input; anything about holds or motion.
-/
import Definitions.Def_APFB02_ToldApart
import Theorems.Thm_APFPaper5_Worlds_free_pair
import Theorems.Thm_APFB02_r2_checks

set_option autoImplicit false
namespace APFPaper5.Worlds

theorem world_C_reads_tell_apart :
    ∀ x y : Fin 4, dA x = dA y → dB x = dB y → x = y := by
  decide

theorem world_C_told_apart :
    APFB02.ToldApart contC (fun (d : Dist4) (x : Fin 4) => d.val x) := by
  intro x y h
  have hA : dA x = dA y := h ⟨dA, Or.inl rfl⟩
  have hB : dB x = dB y := h ⟨dB, Or.inr rfl⟩
  rw [world_C_reads_tell_apart x y hA hB]

theorem world_C_meets_all_three :
    EightHoldOn4 contC ∧
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contC) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 ∧
    APFB02.ToldApart contC (fun (d : Dist4) (x : Fin 4) => d.val x) :=
  ⟨world_C_eight_hold, world_C_meets_B02_r2, world_C_told_apart⟩

end APFPaper5.Worlds
