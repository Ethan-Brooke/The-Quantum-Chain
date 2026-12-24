/-
name: APFSib_AStepThatWipesEveryRecordAndOneThatARecordStopsAndOneThatLeavesAloneWhateverIsKept
title: A step that wipes every record and one that a record stops and one that leaves alone whatever is kept
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the kept record tested (Closet sib/Research/The_kept_record_tested_2026-12-23), 23 December 2026, 19:20. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: wiping, stopping, leavingAlone, drawThenKnock, carries, startsFrom. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_K2_with_a_fixed_reference_and_K3_with_the_circle_exact_hold_for_any_step_of_the_rebuilt_occupant_that_does_the_plain_things_and_goes_by_what_is_read_and_what_is_kept

set_option autoImplicit false

namespace APFSib.AnyStep

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

variable (M : Made)

/-- **Nothing stays:** every hold runs, whatever is kept, and wipes all the records. -/
def wiping : Steps M where
  R := fun _ _ f => match f with
    | Fr.hold h => fun x y => y = (M.act _ h x.1, ∅)
    | Fr.draw o => fun x y => y = (x.1, insert o x.2) ∧ readAgainst (M.outs _ x.1) o = true
  does := fun h x y r => by rw [show y = _ from r]
  runs := fun h x _ => ⟨_, rfl⟩
  keepsNone := fun h x y _ r => by rw [show y = _ from r]
  drawnWhereMarked := fun o x => ⟨fun ⟨_, r⟩ => r.2, fun h => ⟨_, rfl, h⟩⟩
  leaves := fun o x y r => by rw [r.1]

/-- **A record stops everything:** once anything is kept, no hold runs at all. -/
def stopping : Steps M where
  R := fun _ _ f => match f with
    | Fr.hold h => fun x y => y = (M.act _ h x.1, ∅) ∧ x.2 = ∅
    | Fr.draw o => fun x y => y = (x.1, insert o x.2) ∧ readAgainst (M.outs _ x.1) o = true
  does := fun h x y r => by rw [r.1]
  runs := fun h x hx => ⟨_, rfl, hx⟩
  keepsNone := fun h x y _ r => by rw [r.1]
  drawnWhereMarked := fun o x => ⟨fun ⟨_, r⟩ => r.2, fun h => ⟨_, rfl, h⟩⟩
  leaves := fun o x y r => by rw [r.1]

/-- **A hold goes on only if it leaves alone whatever is kept,** at every reading and not just at this one. -/
def leavingAlone : Steps M where
  R := fun g _ f => match f with
    | Fr.hold h => fun x y => y = (M.act _ h x.1, x.2) ∧ ∀ o ∈ x.2, ∀ q : Outs (g + 1), readAgainst (h.act q) o = readAgainst q o
    | Fr.draw o => fun x y => y = (x.1, insert o x.2) ∧ readAgainst (M.outs _ x.1) o = true
  does := fun h x y r => by rw [r.1]
  runs := fun h x hx => ⟨_, rfl, fun o ho => by rw [hx] at ho; exact absurd ho (Finset.notMem_empty o)⟩
  keepsNone := fun h x y hx r => by rw [r.1]; exact hx
  drawnWhereMarked := fun o x => ⟨fun ⟨_, r⟩ => r.2, fun h => ⟨_, rfl, h⟩⟩
  leaves := fun o x y r => by rw [r.1]

/-- One ring beside the reference: draw its first output, and then knock it once. -/
def drawThenKnock : Word Fr 1 1 := Word.cons (Fr.draw (0, false)) (after (holdsOf [RMove.knock (0 : Fin 1)]) (Word.nil 1))

/-- How a hold carries readings. -/
def carries {g : ℕ} (h : Hold (g + 1)) (p : Outs g) : Outs g := readAgainst (h.act (place p))

/-- The readings a word can be run from, with the records `K` kept already and all of them marked. -/
def startsFrom {g h : ℕ} (w : Word Fr g h) (K : Finset (Rd g)) (p : Outs g) : Prop :=
  (∀ o ∈ K, p o = true) ∧ ∃ x : StM M g, x.2 = K ∧ readAgainst (M.outs g x.1) = p ∧ ∃ y, Executes (leavingAlone M).R w x y

end APFSib.AnyStep
