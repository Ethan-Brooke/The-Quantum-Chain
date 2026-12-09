/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFClosedWorld_RecordClassAFamilysMemberKeptRecordsEachMembersTwoModulatorsReadAtTheirHeldPairsAsRow467sRecordProfilesKeptMemberByMember
title: The record class for families at a point (row 405's families): a family's member-kept records, each
 member's two modulators read at their held pairs (cells 3 and 7) as row 467's committed record profiles, kept
 member by member; the members' held pairs; and a decoding of a record profile back to its pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Record 131 (the author, 2026-12-07 09:08: "Record class"): the record-class question
 for families (calls 6 and 12, records 110 and 111) is taken next at this seat. BASIS 25: call 7 stays while
 calls 6 and 12 stand; the hinge is what a family's records are. The Seeker's core work of 2026-12-07 (onWire,
 noNumberDecoder; built at this seat, NOTE on pass 437). Row 405 (Sib's lead L15), statements 9 and 10; row 467
 (recordProfile, OccupantSteps, CanRest, restOrKnockPlace); row 468 (Sib's step 2).
status: DEFINITIONS. Supplied: the reading of a member's modulator at its held pair is row 466's and 467's
 place of pairs; the bridge from the physical modulator to that place is not typed here (for rings it is the
 Seeker's tracks and normal, not in the tree).
statement: in words.
 1. modPair s: a modulator's held pair, the two outputs waysOf reads (cells 3 and 7 of readsCell s).
 2. memberPairs fam: the members' held pairs, member by member, in order.
 3. RecordProfile: a committed record profile at the place of pairs (row 467).
 4. memberRecords fam: the family's member-kept records: for each member, the record profiles of its two
    modulators at their held pairs, at row 466's place (rest or knock), kept member by member.
 5. waysOfPair q: the ways a member holds, from its two held pairs (as waysOf).
 6. decodeProfile r, decodePair: a record profile read back to the held pair it is the profile of (by choice;
    well defined on profiles that are some pair's).
note: One place per modulator; the many-places questions are not in it. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Definitions.Def_APFClosedWorld_UnderCalls44And45AsNamedHypothesesAPlaceWithKindsOfStepItsMarksReadAsVariablesAndTheOccupantsOwnStepsAsAStructure
import Definitions.Def_APFOne_AFamilyOfContextsOfTwoModulatorsAtAPointTheWaysEachHoldsTheTallyTheyHoldAndTheirCountsOneAndTwoWaysAtATime

set_option autoImplicit false

namespace APFClosedWorld.RecordClass

open APFOne.FamilyAtAPoint
open APFMark.Inside (St modulator readsCell)
open APFSib.UnitWays (UWay Tally single)
open APFClosedWorld.Occupant

/-- A modulator's held pair: the two outputs `waysOf` reads, cells 3 and 7. -/
def modPair (s : St modulator) : Bool × Bool := ((readsCell s).2 3, (readsCell s).2 7)

/-- The members' held pairs, member by member, in order. -/
def memberPairs (fam : Family) : List ((Bool × Bool) × (Bool × Bool)) :=
  fam.map fun c => (modPair c.1, modPair c.2)

/-- A committed record profile at the place of pairs (row 467). -/
abbrev RecordProfile : Type := (Nat → Bool) → Nat → Bool → Prop

/-- **A family's member-kept records**: for each member, the committed record profiles of its two modulators at
their held pairs, at row 466's place (rest or knock), kept member by member. -/
def memberRecords (fam : Family) : List (RecordProfile × RecordProfile) :=
  fam.map fun c => (restOrKnockPlace.recordProfile (modPair c.1), restOrKnockPlace.recordProfile (modPair c.2))

/-- The ways a member holds, from its two held pairs. -/
def waysOfPair (q : (Bool × Bool) × (Bool × Bool)) : Tally :=
  fun v => single (true, q.1.1, q.1.2) v + single (false, q.2.1, q.2.2) v

/-- A record profile read back to the held pair it is the profile of. -/
noncomputable def decodeProfile (r : RecordProfile) : Bool × Bool := by
  classical
  exact if h : ∃ p : Bool × Bool, restOrKnockPlace.recordProfile p = r then Classical.choose h else (false, false)

/-- A member's two record profiles read back to its two held pairs. -/
noncomputable def decodePair (r : RecordProfile × RecordProfile) : (Bool × Bool) × (Bool × Bool) :=
  (decodeProfile r.1, decodeProfile r.2)

end APFClosedWorld.RecordClass
