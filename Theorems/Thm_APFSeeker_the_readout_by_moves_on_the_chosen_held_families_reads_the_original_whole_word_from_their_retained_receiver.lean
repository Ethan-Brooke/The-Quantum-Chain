/-
APF Foundation Ledger — research theorem node
name: APFSeeker_the_readout_by_moves_on_the_chosen_held_families_reads_the_original_whole_word_from_their_retained_receiver
title: On the compact 097 held families, the readout by moves reads an admitted continuation with all keys spent
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 457 statement 7, Builder515's original sector and representative, HeldEnd097.historyAdmission97.
statement: Every property of the complete reached representative is read by moves on this sector. In particular the predicate for native execution and whole-prefix union capacity is read there; on an actual history this is precisely admission of the concatenated word.
-/
import Theorems.Thm_APFSib_F2_the_readout_hword_is_exactly_D_OM_on_held_families_so_a_word_telling_two_of_one_oriented_multiplicity_apart_refutes_it_and_on_a_sector_it_is_the_sector_ends_premise
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOriented APFOccupant.AnyRings
open APFSib.MobiusOccupant.Readout
open Seeker.Builder515 Seeker.HeldEnd097
open Seeker.Dispatch (Room keys)

namespace Seeker.SectorRead170

/-- Statement 7 of packet 23 at the canonical sectors and actual whole-room representative from 097. -/
theorem finish (P : Room → Prop) : ReadByMoves S97 (fun f => P (rep97 f)) := by
  apply retention_and_locality_on_a_held_sector_give_the_readout S97 _ rep97
  · rintro f ⟨p, _, rfl⟩
    exact (heldMembers97 p).2
  · intro f hf g hg eq
    exact rep97_eq_of_reading f g hf hg
      (reading_of_numN f g ((one_number_exactly_when_one_oriented_multiplicity _ _).2 eq))
  · intro _ f _ g _ same
    change rep97 f = rep97 g at same
    change P (rep97 f) ↔ P (rep97 g)
    rw [same]

/-- The represented predicate uses both native execution and the entire prefix union. The spelling as
a predicate on families does not require identifying a history with a component of the receiver. -/
theorem paid (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {h : Ctx} (u : Word Fr gTwo h) :
    ∃ ex : FamilyN 2 → Prop, ReadByMoves S97 ex ∧ ∀ p ∈ domain97,
      (ex (sourceFamily97 p) ↔ InClass C gTwo p.1 ⟨h, (prefix97 p).append u⟩) := by
  let P : Room → Prop := fun x => (∃ z, Executes step u x z) ∧
    calibration gTwo (keys ∪ resource gTwo ⟨h,u⟩) ≤ cap C gTwo
  refine ⟨fun f => P (rep97 f), finish P, ?_⟩
  intro p hp
  have hs : S97 (sourceFamily97 p) := ⟨p, hp, rfl⟩
  obtain ⟨q, hq, same, spec⟩ := rep97_spec _ hs
  have reached : rep97 (sourceFamily97 p) = p.2 :=
    spec.trans (retainsFinish97 q hq p hp (congrArg reading97 same))
  change P (rep97 (sourceFamily97 p)) ↔ _
  rw [reached]
  exact historyAdmission97 C hc hr p hp u

end Seeker.SectorRead170
