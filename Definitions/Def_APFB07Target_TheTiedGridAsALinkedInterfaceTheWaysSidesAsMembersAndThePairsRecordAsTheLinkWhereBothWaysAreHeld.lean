/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFB07Target_TheTiedGridAsALinkedInterfaceTheWaysSidesAsMembersAndThePairsRecordAsTheLinkWhereBothWaysAreHeld
title: The tied grid, the grid half of the world of record, as a linked interface under option 2: the ways' sides are the members, each with its own record, and the pair's record at a place is the link where both ways are held there; and the same grid as bound, every distinction a member with no link charge
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The tied grid's own source data, Def_APFPaper6_TheTieAsAWord and
 Def_APFPaper6_TiedGridSourceData: the distinctions Dn are the ways' sides and the pair's sides at every place; the
 record of each is recOfDn (wayRec for a way's side, pairRec for the pair's); a set of records is sufficient for a
 distinction when it holds that record (suff). The occupant's pair record is the side written false at its place
 (occ, pKeep). The author, 2026-11-28 18:41 Pacific, option 2 (RULING of 18:45). The definition node
 APFB07Target_TheLinkChargeAFamilyHoldingItsMembersJointlyPaysForTheLinksRecordAndA2AndBWUnderIt.
status: SUPPLIED. Names over the tied grid's own data; nothing derived here. Each record is priced 1, as B06's seventh
 sentence prices each record kept at epsilon, here in units of epsilon. Under option 2 a family of the ways' sides that
 holds a side of both ways at a place pays for the pair's record there; the side written false is the one the occupant
 keeps. That reading of which pair record is the link is this seat's. The target is the identity on states and plays no
 part in BW (a).
statement: in words.
 1. jointPlaces F: the places where the family holds a side of the first way and a side of the second.
 2. tiedMemberRecs c F: the records of the family's members, one wayRec for each.
 3. tiedLinkRecs c F: the pair's record at each joint place.
 4. tiedLinked c C: the linked interface at context c with capacity C: members the ways' sides, each costing 1; the
    link charge the number of joint places.
 5. tiedAsBound c C: the grid as bound: every distinction of Dn a member costing 1, and no link charge.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB07Target_TheLinkChargeAFamilyHoldingItsMembersJointlyPaysForTheLinksRecordAndA2AndBWUnderIt
import Definitions.Def_APFPaper6_TiedGridSourceData

set_option autoImplicit false

namespace APFB07Target
open APFPaper6.TurnRule3

/-- 1. The places where both ways are held. -/
def jointPlaces (F : Finset (Bool × V3 × Bool)) : Finset V3 :=
  (F.filter (fun d => d.1 = false)).image (fun d => d.2.1) ∩
    (F.filter (fun d => d.1 = true)).image (fun d => d.2.1)

/-- 2. The members' records. -/
def tiedMemberRecs (c : APFPaper6.TiedGrid.Ctx) (F : Finset (Bool × V3 × Bool)) :
    Finset APFPaper6.TiedGrid.Rc :=
  F.image (fun d => APFPaper6.TiedGrid.wayRec d.1 c d.2.1 d.2.2)

/-- 3. The link records. -/
def tiedLinkRecs (c : APFPaper6.TiedGrid.Ctx) (F : Finset (Bool × V3 × Bool)) :
    Finset APFPaper6.TiedGrid.Rc :=
  (jointPlaces F).image (fun p => APFPaper6.TiedGrid.pairRec c p false)

/-- 4. The tied grid as a linked interface. -/
abbrev tiedLinked (c : APFPaper6.TiedGrid.Ctx) (C : ℕ) : LinkedInterface ℕ where
  State := APFPaper6.TiedGrid.St
  Dist := Bool × V3 × Bool
  read := fun d x => APFPaper6.TiedGrid.readSide c (Sum.inl d) x
  eps := fun _ => 1
  floor := 1
  cap := C
  Target := APFPaper6.TiedGrid.St
  target := id
  link := fun F => (jointPlaces F).card

/-- 5. The tied grid as bound. -/
abbrev tiedAsBound (c : APFPaper6.TiedGrid.Ctx) (C : ℕ) : LinkedInterface ℕ where
  State := APFPaper6.TiedGrid.St
  Dist := APFPaper6.TiedGrid.Dn
  read := fun d x => APFPaper6.TiedGrid.readSide c d x
  eps := fun _ => 1
  floor := 1
  cap := C
  Target := APFPaper6.TiedGrid.St
  target := id
  link := fun _ => 0

end APFB07Target
