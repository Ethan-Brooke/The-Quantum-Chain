/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFB06_the_typings_of_the_reduced_B06_are_carried_along_a_renaming_of_the_distinctions
title: The typings of the reduced B06's record sentences do not depend on how the distinctions are named: serving, what a family needs, drawing exactly, one record each, every record drawn, and every part drawn alone are carried along a one-to-one renaming of the distinctions
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The pull-back seat's Def_APFPaper1_DrawingIsKeeping, Def_APFPaper1_OneRecordEach
 and Def_APFPaper1_DrawsExactly, and its Def_APFPaper5_K1_SourcePartyScore (SourceServes, sourceNeeds),
 in this tree with their bytes unchanged; their definitions were read in full. Def_APFB06_PhysicalDomain
 (taskEquiv), which is why this is wanted: a world's distinctions reach B06's declared form through a
 renaming as B06 tasks.
status: PROVED. General: no world, no input, no named hypothesis. It is about the pull-back seat's
 typings, which are proposals and not declared forms.
consumes_inputs: none.
statement:
 - (serving_is_carried_along_a_renaming, what_a_family_needs_is_carried_along_a_renaming) for two
   families that the renaming matches member for member.
 - (drawing_exactly_is_carried_along_a_renaming, one_record_each_is_carried_along_a_renaming,
   every_record_drawn_is_carried_along_a_renaming, every_part_drawn_alone_is_carried_along_a_renaming)
   the four typings, from the distinctions as named to the distinctions as renamed.
not claimed: the converse directions, which are not needed here and not typed; anything about the bill
 (it does not mention distinctions); that the typings are faithful to the sentences. No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper1_DrawsExactly
import Mathlib.Data.Finset.Image

set_option autoImplicit false

namespace APFB06

section

variable {T D P Record : Type*} (e : T ≃ D)
variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
variable (usesToRealize : P → D → Set Record → Prop)

/-- A protocol serves a family of renamed distinctions exactly when it serves the family they name. -/
theorem serving_is_carried_along_a_renaming (p : P) (ST : Finset T) (SD : Finset D)
    (hS : ∀ t, t ∈ ST ↔ e t ∈ SD) :
    APFPaper5.K1.SourceServes maintained (fun q s t => sufficient q s (e t))
        (fun q t s => usesToRealize q (e t) s) p ST ↔
      APFPaper5.K1.SourceServes maintained sufficient usesToRealize p SD := by
  constructor
  · intro h d hd
    have ht : e.symm d ∈ ST := by
      apply (hS (e.symm d)).mpr
      rw [Equiv.apply_symm_apply]
      exact hd
    obtain ⟨sigma, h1, h2, h3⟩ := h (e.symm d) ht
    have h2' : sufficient p sigma (e (e.symm d)) := h2
    have h3' : usesToRealize p (e (e.symm d)) sigma := h3
    rw [Equiv.apply_symm_apply] at h2' h3'
    exact ⟨sigma, h1, h2', h3'⟩
  · intro h t ht
    exact h (e t) ((hS t).mp ht)

/-- The records a family of renamed distinctions needs are the records the family they name needs. -/
theorem what_a_family_needs_is_carried_along_a_renaming (ST : Finset T) (SD : Finset D)
    (hS : ∀ t, t ∈ ST ↔ e t ∈ SD) :
    APFPaper5.K1.sourceNeeds maintained (fun q s t => sufficient q s (e t))
        (fun q t s => usesToRealize q (e t) s) ST =
      APFPaper5.K1.sourceNeeds maintained sufficient usesToRealize SD := by
  ext a
  constructor
  · intro h
    show ∀ q : P, APFPaper5.K1.SourceServes maintained sufficient usesToRealize q SD →
      a ∈ maintained q
    intro q hq
    exact h q ((serving_is_carried_along_a_renaming e maintained sufficient usesToRealize q ST SD
      hS).mpr hq)
  · intro h
    show ∀ q : P, APFPaper5.K1.SourceServes maintained (fun q s t => sufficient q s (e t))
      (fun q t s => usesToRealize q (e t) s) q ST → a ∈ maintained q
    intro q hq
    exact h q ((serving_is_carried_along_a_renaming e maintained sufficient usesToRealize q ST SD
      hS).mp hq)

/-- A protocol that draws exactly a family draws exactly the family of its renamed distinctions. -/
theorem drawing_exactly_is_carried_along_a_renaming (tested : D → Prop) (p : P) (ST : Finset T)
    (SD : Finset D) (hS : ∀ t, t ∈ ST ↔ e t ∈ SD)
    (h : APFPaper1.Source.DrawsExactly maintained sufficient usesToRealize tested p SD) :
    APFPaper1.Source.DrawsExactly maintained (fun q s t => sufficient q s (e t))
      (fun q t s => usesToRealize q (e t) s) (fun t => tested (e t)) p ST := by
  refine ⟨(serving_is_carried_along_a_renaming e maintained sufficient usesToRealize p ST SD
    hS).mpr h.1, ?_⟩
  intro t htest hdraw
  exact (hS t).mpr (h.2 (e t) htest hdraw)

/-- One record each, of the distinctions as renamed. -/
theorem one_record_each_is_carried_along_a_renaming
    (h : APFPaper1.Source.OneRecordEach maintained sufficient usesToRealize) :
    APFPaper1.Source.OneRecordEach maintained (fun q s t => sufficient q s (e t))
      (fun q t s => usesToRealize q (e t) s) := by
  obtain ⟨recordOf, hrec⟩ := h
  exact ⟨fun t => recordOf (e t), fun p t => hrec p (e t)⟩

/-- Every record a protocol keeps is drawn, of the distinctions as renamed. -/
theorem every_record_drawn_is_carried_along_a_renaming (tested : D → Prop)
    (h : APFPaper1.Source.EveryRecordIsDrawn maintained sufficient usesToRealize tested) :
    APFPaper1.Source.EveryRecordIsDrawn maintained (fun q s t => sufficient q s (e t))
      (fun q t s => usesToRealize q (e t) s) (fun t => tested (e t)) := by
  intro p r hr
  obtain ⟨SD, hne, htest, hserves, hneeds⟩ := h p r hr
  have hS : ∀ t, t ∈ SD.map e.symm.toEmbedding ↔ e t ∈ SD := by
    intro t
    constructor
    · intro ht
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
      show e (e.symm d) ∈ SD
      rw [Equiv.apply_symm_apply]
      exact hd
    · intro ht
      exact Finset.mem_map.mpr ⟨e t, ht, Equiv.symm_apply_apply e t⟩
  refine ⟨SD.map e.symm.toEmbedding, Finset.map_nonempty.mpr hne, ?_, ?_, ?_⟩
  · intro t ht
    exact htest (e t) ((hS t).mp ht)
  · exact (serving_is_carried_along_a_renaming e maintained sufficient usesToRealize p _ SD
      hS).mpr hserves
  · rw [what_a_family_needs_is_carried_along_a_renaming e maintained sufficient usesToRealize _ SD
      hS]
    exact hneeds

/-- Every part drawn alone, of the distinctions as renamed. -/
theorem every_part_drawn_alone_is_carried_along_a_renaming (tested : D → Prop) (ST0 : Finset T)
    (SD0 : Finset D) (hS0 : ∀ t, t ∈ ST0 ↔ e t ∈ SD0)
    (h : APFPaper1.Source.EveryPartDrawnAlone maintained sufficient usesToRealize tested SD0) :
    APFPaper1.Source.EveryPartDrawnAlone maintained (fun q s t => sufficient q s (e t))
      (fun q t s => usesToRealize q (e t) s) (fun t => tested (e t)) ST0 := by
  intro ST hsub
  have hSD : ST.map e.toEmbedding ⊆ SD0 := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hd
    exact (hS0 t).mp (hsub ht)
  obtain ⟨q, hq⟩ := h (ST.map e.toEmbedding) hSD
  refine ⟨q, drawing_exactly_is_carried_along_a_renaming e maintained sufficient usesToRealize
    tested q ST _ ?_ hq⟩
  intro t
  exact (Finset.mem_map' e.toEmbedding).symm

end

end APFB06
