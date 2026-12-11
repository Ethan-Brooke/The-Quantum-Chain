/-
APF Foundation Ledger — definition node (Sib, 2026-12-07; master header 2026-12-10; not gated, not reviewed)
name: APFSib_MemberKeptRecordsOnTheRingEachHeldRingsCommittedRecordProfileAtItsPairKeptMemberByMember
title: Member-kept records on the ring: each ring's committed record profile at its pair, kept member by member
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Row 469's `memberRecords` (at a point, on modulators), carried to the ring's families (row 471's
 `ringPairs`). For step 1a of the builder's PLAN of 2026-12-07 13:12. A direction; not a ruling.
status: SUPPLIED. A reading only.
statement: in words. A ring family's member-kept records: for each member, the committed record profiles of its
 two rings at their pairs, kept member by member.
note: A reading only; that a family keeps member records is call 48's choice.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFClosedWorld_RecordClassAFamilysMemberKeptRecordsEachMembersTwoModulatorsReadAtTheirHeldPairsAsRow467sRecordProfilesKeptMemberByMember
import Definitions.Def_APFClosedWorld_ContinuationEndOnTheRingAFamilyOfRingsReadRingByRingAtMarks3And7AlongACommonFutureOfRestsAndKnocksAndB01ReadAsWritten

set_option autoImplicit false

namespace APFSib.MemberRecordsOnTheRing

/-- **A ring family's member-kept records**: for each member, the committed record profiles of its two rings at
their pairs, at row 466's place, kept member by member. -/
def ringRecords (fam : APFOne.FamilyOnTheRing.Family) :
    List (APFClosedWorld.RecordClass.RecordProfile × APFClosedWorld.RecordClass.RecordProfile) :=
  (APFClosedWorld.ContinuationEndOnTheRing.ringPairs fam).map fun q =>
    (APFClosedWorld.Occupant.restOrKnockPlace.recordProfile q.1,
      APFClosedWorld.Occupant.restOrKnockPlace.recordProfile q.2)

end APFSib.MemberRecordsOnTheRing
