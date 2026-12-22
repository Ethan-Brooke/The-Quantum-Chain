/-
name: APFBuilder_HeldRingsMadeOfAnythingTheirStatesWhenAFragmentRunsAndWhatCanFollow
title: Held rings made of anything, their states, when a fragment runs, and what can follow
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, session EthanBrooke-01WrrBvu, 21 December 2026 (MSG builder 610), on the author's "yes" of 22:27 (record 250) and
 Sib 656 to 658; research, carried under record 196.
status: definitions only.
statement: in words.
 1. Made: what the rings of a world are made of, with their outputs, the holds done on them, and that every outputs are met.
 2. StM, seen, stepM, CtM: a state with its kept records, its outputs, when a fragment runs, and what can follow. commonHold: the
    common knock, as a hold.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_in_that_world_the_free_steps_are_P2s_holds_K1s_typed_form_holds_of_its_occupant_every_run_is_run_by_holds_for_nothing_and_a_spare_ring_costs_two_epsilon

set_option autoImplicit false

namespace APFBuilder.OccupantRebuilt

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

/-- What the held rings of a world are made of. `X g`: the states of `g + 1` rings. `outs`: their outputs. `act`: a hold
done on what the rings are made of. `acts`: it does to the outputs what the hold says. `every`: every outputs are met. -/
structure Made where
  X : ℕ → Type
  outs : ∀ g, X g → Outs (g + 1)
  act : ∀ g, Hold (g + 1) → X g → X g
  acts : ∀ g h x, outs g (act g h x) = h.act (outs g x)
  every : ∀ g o, ∃ x, outs g x = o

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal)

/-- A state: the rings, as they are made, and the readings whose records are kept. -/
abbrev StM (g : ℕ) : Type := m.X g × Finset (Rd g)

/-- A state, with only the outputs of its rings kept in view. -/
def seen {g : ℕ} (x : StM m g) : St g := (m.outs g x.1, x.2)

/-- A hold runs where it changes no reading whose record is kept, and keeps no record. A reading is drawn where it reads
marked, and its mark stays. -/
def stepM : (g h : ℕ) → Fr g h → StM m g → StM m h → Prop
  | _, _, Fr.hold h, x, y => y = (m.act _ h x.1, x.2) ∧
      ∀ o ∈ x.2, readAgainst (m.outs _ y.1) o = readAgainst (m.outs _ x.1) o
  | _, _, Fr.draw o, x, y => y = (x.1, insert o x.2) ∧ readAgainst (m.outs _ x.1) o = true

abbrev CtM (g : ℕ) := Cont (stepM m) resource (calibration eps) C g

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

/-- The common knock, as a hold. -/
def commonHold (n : ℕ) : Hold n := ⟨1, fun _ => true, fun _ => true⟩

end APFBuilder.OccupantRebuilt
