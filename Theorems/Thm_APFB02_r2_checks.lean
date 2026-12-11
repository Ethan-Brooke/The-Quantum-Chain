/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_r2_checks
title: The proposed form of B02 tested on the supplied worlds: World C meets it, World T fails it, and Worlds U, S and N still meet it
inputs_revision: 2026-11-14.1
revision_note: written before the install; "proposed" in this header refers to the Lean form, which is still a
 proposal. The sentence itself is in B02 at FOUNDATION_INPUTS revision 2026-11-14.1. "Eight hold" in the names of the
 world theorems means the Lean forms as they stood at revision 2026-10-04.1.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-14 03:11 HST ("Add it to b02"). Def_APF_B02_DeclaredInput_r2_proposed.
 Thm_APFPaper5_Worlds_eight_hold, Thm_APFPaper5_Worlds_tied_pair, Thm_APFPaper5_Worlds_free_pair,
 Thm_APFB02_told_apart, Thm_APFB02_each_takes_both_sides.
consumes_inputs: none as hypotheses. Declared and proposed forms are PROVED or REFUTED of supplied data, which
 certifies nothing about the physical inputs.
statement: (two_object_worlds_meet_the_cube) on the two-object data every combination of sides is held.
 (world_C_meets_B02_r2) World C meets the proposed form. (world_T_fails_B02_r2) World T does not.
 (world_U_meets_B02_r2, world_S_meets_B02_r2, world_N_meets_B02_r2) Worlds U, S and N meet it.
reading: adding the sentence to B02 removes World T and nothing else among this seat's test worlds. The
 other seven declared forms hold in each of these worlds as before, so with the sentence added it is still
 not derivable that a hold erases nothing (World U), that anything moves (World S), or that a region's
 distinctions tell its states apart (World N).
not_claimed: that the proposed form is installed; anything about the physical inputs.
-/
import Definitions.Def_APF_B02_DeclaredInput_r2_proposed
import Theorems.Thm_APFPaper5_Worlds_eight_hold
import Theorems.Thm_APFB02_told_apart
import Theorems.Thm_APFB02_each_takes_both_sides

set_option autoImplicit false
namespace APFPaper5.Worlds

theorem two_object_worlds_meet_the_cube :
    APFB02.EveryCombinationHeld (fun (d : Dist) (x : Bool) => d.val x) := by
  intro S v
  refine ⟨v ⟨id, rfl⟩, fun e he => ?_⟩
  have he' : e = ⟨id, rfl⟩ := Subtype.ext e.2
  rw [he']
  rfl

theorem world_C_meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Fin 4) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contC) (fun _ d => d = dA ∨ d = dB) maint3 suff4 uses4 :=
  ⟨world_C_eight_hold.2.1,
    fun _ => APFB02.everyCombinationHeld_of_eachTakesBothSides _ world_C_each_alone⟩

theorem world_T_fails_B02_r2 :
    ¬ APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Fin 3) (Q := fun _ => List Bool)
      (P := fun _ => Proto3) (Record := fun _ => Bool)
      (fun _ => contT) (fun _ d => d = dLow ∨ d = dHigh) maint3 suff3 uses3 := fun h =>
  world_T_not_each_alone (APFB02.eachTakesBothSides_of_everyCombinationHeld _ (h.2 ()))

theorem world_U_meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Bool) (Q := fun _ => List Bool)
      (P := fun _ => Proto) (Record := fun _ => Unit)
      (fun _ => contU) (fun _ d => d = id) maint suff uses :=
  ⟨world_U_eight_hold.2.1, fun _ => two_object_worlds_meet_the_cube⟩

theorem world_S_meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Bool) (Q := fun _ => List Bool)
      (P := fun _ => Proto) (Record := fun _ => Unit)
      (fun _ => contS) (fun _ d => d = id) maint suff uses :=
  ⟨world_S_eight_hold.2.1, fun _ => two_object_worlds_meet_the_cube⟩

theorem world_N_meets_B02_r2 :
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Fin 3) (Q := fun _ => List Bool)
      (P := fun _ => Proto) (Record := fun _ => Unit)
      (fun _ => contT) (fun _ d => d = dLow) maint suffN usesN :=
  ⟨world_N_eight_hold.2.1, fun _ => world_N_cube⟩

end APFPaper5.Worlds
