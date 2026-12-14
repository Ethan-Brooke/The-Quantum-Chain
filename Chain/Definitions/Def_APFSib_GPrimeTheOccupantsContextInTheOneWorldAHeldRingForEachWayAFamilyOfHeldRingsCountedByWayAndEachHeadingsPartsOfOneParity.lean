/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_GPrimeTheOccupantsContextInTheOneWorldAHeldRingForEachWayAFamilyOfHeldRingsCountedByWayAndEachHeadingsPartsOfOneParity
title: G′: the occupant's context in the one world; a held ring for each way; a family of held rings counted by way;
 and each heading's parts of one parity
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 09:37: "Do it", of G′, the bridge between the original occupant and the
 counted one (MSG sib 447; Seeker 162: "the missing physical bridge remains the identification between the reached
 original field and the place value of the held contexts"). Draft v3's bridge G′; record 107 ("a place is the
 family of contexts at a point"; "derive it"). Used: the one world's two modulators (APFMark.Inside.firstOf,
 secondOf, readsCell); the master's toN, CtxN, WayN, numN (APFOccupant.AnyRings); K1's ring state and held
 (APFPaper5.K1.SideAndRing); this packet's sixteenth file (placeNum, ringsOf). Basis line: built against master
 bbc14e6, BASIS 58; bears on record 107 and call 8; no counted end imports it.
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. (ctxOfMods) The occupant's context in the one world: the cell each of its two modulators reads, as a context of
    rings 0 and 1.
 2. (heldWay) For each way, a held ring whose marks 3 and 7 are the way's two outputs.
 3. (memberWays, ringsTally) A family of rings, each on one heading: the ways it holds.
 4. (ringsOfCounts) For counts of each way, the family holding that many copies of the way's held ring on its
    heading.
 5. (PartsPaired) Each heading's two parts of a place's number are of one parity.
 6. (countsFor) For a place's number, a count of each way: on each heading, the halves of the sum and of the
    difference of its two parts, each split into its part above nought and below.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoHeldRingsNumbersAsTheNumberOfAPlaceOfTheGridWorldWhatAFamilyOfContextsPutsAtAPlaceTheGridsTurnReadOnTheRingsAndAKnockOfOneRing
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Definitions.Def_APFMark_TwoModulatorsInOneContext

set_option autoImplicit false

namespace APFSib.MobiusOccupant.Bridge

open APFPaper6.TurnRule3 APFOccupant.AnyRings APFSib.MobiusOccupant.RingsAsFields

/-- 1. The occupant's context in the one world: the cell each modulator reads, as a context of rings 0 and 1. -/
def ctxOfMods (z : APFMark.Listed.St (1, 17)) : CtxN 2 :=
  toN (APFMark.Inside.readsCell (APFMark.Inside.firstOf z), APFMark.Inside.readsCell (APFMark.Inside.secondOf z))

/-- 2. For each way, a held ring whose marks 3 and 7 are the way's two outputs. -/
def heldWay : Bool → Bool → APFPaper5.K1.SideAndRing.St
  | false, false => (true, ![false, false, true, false, false, true, true, false])
  | false, true => (false, ![false, false, true, false, true, false, false, true])
  | true, false => (false, ![true, false, false, true, false, false, true, false])
  | true, true => (true, ![false, true, false, true, false, false, false, true])

/-- 3. The way a ring on a heading holds: its heading, and its marks 3 and 7. -/
def memberWays (m : Fin 2 × APFPaper5.K1.SideAndRing.St) : WayN 2 → ℤ :=
  fun v => if v = (m.1, m.2.2 3, m.2.2 7) then 1 else 0

/-- 3. The ways a family of rings, each on one heading, holds. -/
def ringsTally (fam : List (Fin 2 × APFPaper5.K1.SideAndRing.St)) : WayN 2 → ℤ := (fam.map memberWays).sum

/-- 4. For counts of each way, the family holding that many copies of the way's held ring on its heading. -/
noncomputable def ringsOfCounts (t : WayN 2 → ℤ) : List (Fin 2 × APFPaper5.K1.SideAndRing.St) :=
  (Finset.univ : Finset (WayN 2)).toList.flatMap fun v => List.replicate (t v).toNat (v.1, heldWay v.2.1 v.2.2)

/-- 5. Each heading's two parts of a place's number are of one parity. -/
def PartsPaired (q : Num4) : Prop := (q.r - q.x) % 2 = 0 ∧ (q.y - q.z) % 2 = 0

/-- 6. For a place's number, a count of each way. -/
def countsFor (q : Num4) : WayN 2 → ℤ := fun v =>
  match v.2 with
  | (false, false) => max (((ringsOf q v.1).re + (ringsOf q v.1).im) / 2) 0
  | (true, true) => max (-(((ringsOf q v.1).re + (ringsOf q v.1).im) / 2)) 0
  | (false, true) => max (((ringsOf q v.1).re - (ringsOf q v.1).im) / 2) 0
  | (true, false) => max (-(((ringsOf q v.1).re - (ringsOf q v.1).im) / 2)) 0

end APFSib.MobiusOccupant.Bridge
