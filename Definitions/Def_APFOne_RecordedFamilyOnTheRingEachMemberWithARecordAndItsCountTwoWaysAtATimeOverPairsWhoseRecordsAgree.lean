/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_RecordedFamilyOnTheRingEachMemberWithARecordAndItsCountTwoWaysAtATimeOverPairsWhoseRecordsAgree
title: A recorded family on the ring: each member with a record kept beside it, and its count two ways at a time
 taken over the pairs of members whose records agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The builder's PLAN of 2026-12-07 13:12, route 1, step 1b, taken by this seat on Sib's
 word (MSG 214, 13:27: "This seat agrees you take it as 1b") and the author's of 13:44: "She answered proceed".
 D6 of the ledger of rulings (2026-11-20): "Making a record changes what is held unrecorded". The family is row
 414's (Def_APFOne_AFamilyOnSpencerBrownsRingContexts...): countTwo sums over every pair of members. The
 physics behind the reading: which-path records and the quantum eraser (Englert 1996; Scully and Druhl 1982),
 as in the builder's REVIEW of 10:52, themes D and E.
status: SUPPLIED definitions, each a typing choice of this seat and none ruled: that a member's record is read
 as a whole number kept beside it; and that two members whose records differ are not counted together, as two
 paths with distinct which-path records do not interfere.
statement: definitions only, and no claim.
 1. RecFamily: a family whose members each carry a record.
 2. pairCount P c c': the count of two members together, two ways at a time, by the table P.
 3. countTwoRec P F: a recorded family's count two ways at a time, over the pairs of members whose records
    agree.
 4. unrecorded fam: the family with no member record: every member carries one and the same record.
 5. labelled n fam: the family with each member's own record, n, n+1, and so on.
note: Beside the chain, not under it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AFamilyOnSpencerBrownsRingContextsOfTwoRingsTheWaysEachHoldsTheTallyTheyHoldTheirCountsAndAFieldOfThem

set_option autoImplicit false

namespace APFOne.RecordedFamily

open APFOne.FamilyOnTheRing
open APFSib.UnitWays (UWay Tally single)

/-- A family whose members each carry a record, read as a whole number kept beside the member. -/
abbrev RecFamily : Type := List (ℕ × Ctx2)

/-- The count of two members together, two ways at a time, by the table `P`. -/
def pairCount (P : UWay → UWay → ℤ) (c c' : Ctx2) : ℤ := ∑ v, ∑ v', waysOf c v * P v v' * waysOf c' v'

/-- A recorded family's count two ways at a time, over the pairs of members whose records agree. -/
def countTwoRec (P : UWay → UWay → ℤ) (F : RecFamily) : ℤ :=
  (F.map fun a => (F.map fun b => if a.1 = b.1 then pairCount P a.2 b.2 else 0).sum).sum

/-- The family with no member record: every member carries one and the same record. -/
def unrecorded (fam : Family) : RecFamily := fam.map fun c => (0, c)

/-- The family with each member's own record, from `n`. -/
def labelled : ℕ → Family → RecFamily
  | _, [] => []
  | n, c :: fam => (n, c) :: labelled (n + 1) fam

end APFOne.RecordedFamily
