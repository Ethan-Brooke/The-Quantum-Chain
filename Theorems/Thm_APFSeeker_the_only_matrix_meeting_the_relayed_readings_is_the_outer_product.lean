/-
APF Foundation Ledger — private research, Seeker 221
name: APFSeeker_the_only_matrix_meeting_the_relayed_readings_is_the_outer_product
title: The unique matrix matching all four raw numerical readings is the outer product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 v2.31 and Supplement v7.33, rows 1588, 1660, 2273 and 2277, Builder 484.
statement: The unique matrix matching all four raw numerical readings is the outer product. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_four_scalar_questions_separate_every_matrix_of_a_way
import Theorems.Thm_APFTwoG_the_worlds_moves_of_a_way_on_its_rank_one_matrix_on_the_two_gaussian_number

import Theorems.Thm_APFTwoG_the_K5_reading_numbers_with_one_rank_one_matrix_are_one_B01_object_on_the_two_gaussian_number

set_option autoImplicit false

namespace Seeker.Read221

open APFTwoG APFOne.Choi APFSib.KFiveTarget Matrix Complex
open APFSib.Place (relayM sideM)
open APFTwoG.Place (cpart)
open APFTwoG.MarkWorld (relay partOn)

open APFTwoG.TheKFiveStep (the_worlds_moves_of_a_way_on_its_rank_one_matrix)

theorem diagonal (q : NumG) (j : Fin 2) :
    vecMulVec (cpart q) (star (cpart q)) j j = wt q j := by
  fin_cases j <;> simp [wt, cpart, vecMulVec_apply] <;>
    apply Complex.ext <;> simp [pow_two] <;> ring

theorem realizes (q : NumG) : Matches (vecMulVec (cpart q) (star (cpart q))) q := by
  refine ⟨diagonal q 0, diagonal q 1, ?_, ?_⟩
  · rw [(the_worlds_moves_of_a_way_on_its_rank_one_matrix q true).1]
    exact diagonal _ _
  · rw [(the_worlds_moves_of_a_way_on_its_rank_one_matrix q true).1,
        (the_worlds_moves_of_a_way_on_its_rank_one_matrix (relay q) true).1]
    exact diagonal _ _

theorem forced (X : M) (q : NumG) :
    Matches X q ↔ X = vecMulVec (cpart q) (star (cpart q)) :=
  ⟨fun h => unique h (realizes q), fun e => e.symm ▸ realizes q⟩

/-- A factor of two in both signed amplitudes is invisible to the
original continuation class, yet visible to these tests. -/
theorem differentData :
    ¬ ∃ X : M, Matches X ⟨1,0,0,0⟩ ∧ Matches X ⟨2,0,0,0⟩ := by
  rintro ⟨X,h,k⟩
  have eq := h.1.symm.trans k.1
  norm_num [wt] at eq

theorem noProfile (g : Fin 3) (rec : APFTwoG.MarkWorld.Rc → Bool)
    (F : NumG → M) (ok : ∀ q, Matches (F q) q) :
    ¬ ∀ u v : NumG,
      APFB01.physicalClass (APFTwoG.MarkWorld.InClass g) (rec,u) =
        APFB01.physicalClass (APFTwoG.MarkWorld.InClass g) (rec,v) → F u = F v := by
  intro through
  have h := (APFTwoG.KFiveReading.the_records_forget_the_weight_the_rank_one_matrix_keeps g rec).1
  exact differentData ⟨F ⟨1,0,0,0⟩, ok _, by
    rw [through _ _ h]
    exact ok _⟩

end Seeker.Read221
