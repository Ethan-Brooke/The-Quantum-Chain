/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFClosedWorld_ContinuationEndAFamilysContinuationReadingsMemberByMemberAlongACommonFutureAndB01ReadAsWrittenTwoFamiliesWithOneContinuationProfile
title: The families end read through continuations, as a candidate: a family's continuation readings, member by
 member, at every step of a common future of rests and knocks; and B01 read as written, two families with one
 admissible continuation profile, the members unordered
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. B01, as worded in FOUNDATION_INPUTS: "A physical object is its admissible continuation
 profile. Physical facts are fixed by that structure." Call 7 (record 109): "B01, read for records: two objects no
 record tells apart are one." Call 21 (record 116): the chain's end at a place is "the held object is its
 number", row 405, statement 10, by B01 with the counts. The author to this seat, 2026-12-07 09:47: "is it
 posasible that no two continuation profiles are the same?", and 09:56: "Proceed", read as: restate the families
 end over continuations, as a candidate, and show what it costs. Rows 466, 467, 469.
status: DEFINITIONS for a CANDIDATE end. Nothing here replaces the chain's end; that is the author's.
statement: in words.
 1. famReading fam σ t: at step t of the common future σ (every member rests, or every member is knocked, at
    each step), each member's two held pairs as they then read, member by member. The members' pairs move as row
    466's trajectory.
 2. SameContinuation fam fam': at every step of every common future, the two families' members read alike as a
    collection (the order of the members is not read). This is B01 as written, at the families end: two
    families are one object exactly when they have one admissible continuation profile.
note: The common futures are rests and knocks of the whole family, the admissible continuations of row 466's
 place taken member by member. The bridge from a member's raw modulator to its held pair is the reading of
 waysOf (cells 3 and 7); that the raw state's own continuation reads only through that pair is way (a) (record
 122, part 2), not typed here. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFClosedWorld_RecordClassAFamilysMemberKeptRecordsEachMembersTwoModulatorsReadAtTheirHeldPairsAsRow467sRecordProfilesKeptMemberByMember

set_option autoImplicit false

namespace APFClosedWorld.ContinuationEnd

open APFOne.FamilyAtAPoint
open APFClosedWorld.RecordClass

/-- The family's continuation readings at step `t` of the common future `σ`: each member's two held pairs as
they then read, member by member. -/
def famReading (fam : Family) (σ : Nat → Bool) (t : Nat) : List ((Bool × Bool) × (Bool × Bool)) :=
  (memberPairs fam).map fun q =>
    (APFClosedWorld.RestOrKnock.traj σ q.1 t, APFClosedWorld.RestOrKnock.traj σ q.2 t)

/-- **B01 as written, at the families end**: two families have one admissible continuation profile when, at
every step of every common future, their members read alike as a collection. -/
def SameContinuation (fam fam' : Family) : Prop :=
  ∀ (σ : Nat → Bool) (t : Nat), (famReading fam σ t).Perm (famReading fam' σ t)

end APFClosedWorld.ContinuationEnd
