/-
name: APFSib_WhereTheOccupantOfTheWorldOfHeldRingsSitsWhatItCarriesAndItsWholeProtocol
title: Where the occupant of the world of held rings sits, what it carries, and its whole protocol
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 656 and 657), 21 December 2026, 22:21 and 22:29 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. One bound name, a capital letter that the gate keeps apart, is written Un.
 No statement is changed otherwise.
status: definitions only.
statement: in words.
 1. seat, occupant, whole.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheListOfTheWorldOfHeldRingsItsTasksItsProtocolsAndItsIrreduciblyJointAlignments
import Theorems.Thm_APFSib_in_the_world_of_held_rings_every_combination_of_sides_of_the_listed_outputs_is_held_by_some_state_and_a_word_draws_a_distinction_exactly_when_it_draws_its_output

set_option autoImplicit false

namespace APFSib.HeldRingWorld

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

variable (eps : NNReal) (C : ℕ → NNReal)

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- Where the occupant sits: ring 0 at its first state, the others a half turn from it; nothing drawn yet. -/
def seat (g : ℕ) : St g := (place fun _ => true, ∅)

/-- The occupant: it carries everything its context distinguishes. -/
noncomputable def occupant (g : ℕ) : OriginalAlignment (Ct eps C g) (D eps C hC g) where
  carrier := APFB01.physicalClass _ (seat g)
  carried := Finset.univ.image (tk eps C hC g)
  active := by
    intro t ht
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 ht
    exact (tk_reads eps C hC g o (seat g)).trans (congrFun (every_combination_is_held fun _ => true) o)

/-- Its whole protocol: every listed output drawn, one after another. -/
noncomputable def whole (g : ℕ) : Pr g := pr g (drawAll (Finset.univ : Finset (Rd g)).toList)

end APFSib.HeldRingWorld
