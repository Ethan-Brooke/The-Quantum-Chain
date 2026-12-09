/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-26; not gated, not reviewed)
name: APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords
title: Way B: a state held on a distinction, relative to the records the occupant keeps, is one whose own re-entry every kept record allows and along which that distinction is a mark that re-enters
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-26 20:56 Pacific: "B", to this seat's choice between Way A (held over every
 protocol's records) and Way B (held relative to the records the occupant keeps)
 (RULING_held_is_said_relative_to_the_records_the_occupant_keeps_way_B_2026-11-26). With the ruling of
 20:39 Pacific, a held state is a mark that re-enters.
status: Definition. Under Way B the ruling of 20:39 is read as saying what holding is: a state is held on
 `d` when its own re-entry stays inside what the occupant's records allow and `d` re-enters along it. A
 distinction left unrecorded and at rest is NOT held: it has no side recorded and is not a superposition.
 `K` is the occupant's records; `reenter` is the context's re-entry step.
statement: in words.
 1. HeldOnD reads allows K reenter d x: x is held on d relative to the occupant's records: its run of
    re-entry stays allowed by every kept record, and along it d reads as a mark that re-enters.
 2. KeepsWhatIsAllowed allows K reenter: a re-entry that takes allowed states to allowed states.
 3. CrossesAt reads reenter d: a re-entry that turns d over at every state.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFSib_AHeldStateIsAMarkThatReEnters

set_option autoImplicit false

namespace APFSib.Basement

/-- Way B. The state `x` is held on `d`, relative to the occupant's records `K`, under the re-entry step
`reenter`: every step of its own re-entry is allowed by every record the occupant keeps, and along it `d`
is a mark that re-enters. -/
def HeldOnD {X D Rec : Type*} (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec)
    (reenter : X → X) (d : D) (x : X) : Prop :=
  HeldOn allows K reenter x ∧ ReEnters (fun t => reads d (reenter^[t] x))

/-- A step that keeps what the records allow: from an allowed state it goes to an allowed state. B06 says
of a process that keeps no record that it changes nothing that is recorded; this is that sentence said of
the re-entry step, as a named hypothesis. -/
def KeepsWhatIsAllowed {X Rec : Type*} (allows : Rec → X → Prop) (K : Finset Rec) (reenter : X → X) :
    Prop :=
  ∀ x ∈ APFPaper1.RecordOccupant.allowed allows K, reenter x ∈ APFPaper1.RecordOccupant.allowed allows K

/-- The re-entry step crosses `d` at every state. -/
def CrossesAt {X D : Type*} (reads : D → X → Bool) (reenter : X → X) (d : D) : Prop :=
  ∀ x : X, reads d (reenter x) = !reads d x

end APFSib.Basement
