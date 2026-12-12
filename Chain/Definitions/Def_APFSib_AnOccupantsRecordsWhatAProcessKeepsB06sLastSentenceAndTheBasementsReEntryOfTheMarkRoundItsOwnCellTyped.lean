/-
APF Foundation Ledger — definition node (Sib, atom pass 2, 2026-12-11; not gated, not reviewed)
name: APFSib_AnOccupantsRecordsWhatAProcessKeepsB06sLastSentenceAndTheBasementsReEntryOfTheMarkRoundItsOwnCellTyped
title: An occupant's records, what a process keeps, B06's last sentence, and the basement's re-entry of the mark round
 its own cell, typed
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences quoted below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 14:28 ("proceed"), after MSG sib 366, which named the route to atom AT10 (records
 blind to the common knock) from AT49 and AT51 and promised to state what it needs first. Auditor 081's guards:
 "keeps no record of any distinction the occupant records" is not "keeps no record" without an identification, and
 the knock must be identified as the process. FOUNDATION_INPUTS 2026-12-09.1: B06, sentence 11 (AT49): "A process
 that keeps no record changes nothing that is recorded." Basement (AT51): "Where the occupant keeps no record of a
 mark drawn round its own cell, that mark's re-entry crosses it, and keeps no record of any distinction the occupant
 does record."
status: SUPPLIED definitions. Nothing here is an input.
statement: in words. Over states S, record names ι, the records the occupant keeps R, readings ρ, and what each
 process keeps (keeps P k: process P keeps record k).
 1. (ChangesNothingRecorded) A process leaves every reading of every record the occupant keeps as it was.
 2. (KeepsNoRecord) A process keeps no record at all.
 3. (B06LastSentence) AT49: a process that keeps no record changes nothing that is recorded.
 4. (ReEntryKeepsNoRecordOfTheOccupants) AT51's record clause: where the occupant keeps no record of the mark round
    its own cell, that mark's re-entry keeps no record of any distinction the occupant records. The crossing clause
    is not typed here.
 5. (OwnStepsRecordsAreTheOccupants) The identification the route needs (Auditor 081): every record the occupant's
    own step keeps is a record the occupant keeps.
note: "Changes nothing that is recorded" is read as: every reading of every record the occupant keeps is unchanged
 (Auditor 081: what is recorded, not the whole raw state). No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false

namespace APFSib.RecordBlindRoute

variable {S ι : Type*}

/-- 1. A process changes nothing that is recorded: every reading of every record the occupant keeps is as it
was. -/
def ChangesNothingRecorded (R : ι → Prop) (ρ : ι → S → Bool) (P : S → S) : Prop :=
  ∀ k, R k → ∀ s, ρ k (P s) = ρ k s

/-- 2. A process keeps no record at all. -/
def KeepsNoRecord (keeps : (S → S) → ι → Prop) (P : S → S) : Prop := ∀ k, ¬ keeps P k

/-- 3. B06, sentence 11 (AT49): a process that keeps no record changes nothing that is recorded. -/
def B06LastSentence (keeps : (S → S) → ι → Prop) (R : ι → Prop) (ρ : ι → S → Bool) : Prop :=
  ∀ P, KeepsNoRecord keeps P → ChangesNothingRecorded R ρ P

/-- 4. The basement's re-entry sentence (AT51), its record clause: where the occupant keeps no record of the mark
round its own cell, that mark's re-entry keeps no record of any distinction the occupant records. -/
def ReEntryKeepsNoRecordOfTheOccupants (keeps : (S → S) → ι → Prop) (R : ι → Prop) (cell : ι)
    (reEntry : S → S) : Prop :=
  ¬ R cell → ∀ k, R k → ¬ keeps reEntry k

/-- 5. The identification the route needs: every record the occupant's own step keeps is a record the occupant
keeps. -/
def OwnStepsRecordsAreTheOccupants (keeps : (S → S) → ι → Prop) (R : ι → Prop) (step : S → S) : Prop :=
  ∀ k, keeps step k → R k

end APFSib.RecordBlindRoute
