/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_TheReducedTallyOnOneRingEachWayLessWhatItsReverseCancelsAndTheHeldFamilyThatHoldsIt
title: The reduced tally on one ring, each way less what its reverse cancels, and the held family that holds it
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's packets 077 (Normal77.strip) and 078 (Family78.ringOf, rings), retyped with
 credit onto the master's own definitions: row 525 (WayN, CtxN, FamilyN, oppN) and row 526 (H1 to H4). Second seat
 of the builder on both packets: MSG 215 and MSG 216 (rebuilt here on the master, standard axioms). The author to
 this seat, 2026-12-09 13:40 Pacific: "Yes, proceed. Let's get this on our tree."
status: SUPPLIED definitions. Nothing here is an input.
statement: in words.
 1. (strip) A tally on one ring, reduced: each way's count less the part its reverse cancels, that is, less the
    smaller of its count and its reverse's.
 2. (ringOf) A context of one ring, in a given state.
 3. (rings) The held family that holds a tally on one ring: as many rings held at H3 as the tally's count on way
    (false, false), at H2 for (false, true), at H1 for (true, false), and at H4 for (true, true). Marks 3 and 7 of
    H3, H2, H1 and H4 read those four ways (row 526).
note: Pure bookkeeping. strip reads the basement's side-by-side sentence as arithmetic on counts: a mark beside its
 reverse leaves nothing. No physical removal, no new step and no price is defined. rings is a representation of a
 tally by held contexts; it makes no copies and charges nothing. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFOccupant_AContextOfAnyNumberOfHeldRingsItsWaysAFamilyItsTallyAndItsNumberOneGaussianNumberForEachRing
import Definitions.Def_APFOccupant_TheFourHeldStatesOfASideAndRingAndTwoBooleanTestsForTheFiniteCheckThatFindsThem

set_option autoImplicit false

namespace APFOccupant.Reduced

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing APFOccupant.HeldRing

/-- 1. A tally on one ring, reduced: each way less the part its reverse cancels. -/
def strip (m : WayN 1 → ℤ) : WayN 1 → ℤ := fun w => m w - min (m w) (m (oppN w))

/-- 2. A context of one ring, in the state `x`. -/
def ringOf (x : St) : CtxN 1 := fun _ => x

/-- 3. The held family that holds a tally on one ring. -/
def rings (t : WayN 1 → ℤ) : FamilyN 1 :=
  List.replicate (t (0, false, false)).toNat (ringOf H3) ++ List.replicate (t (0, false, true)).toNat (ringOf H2) ++
    List.replicate (t (0, true, false)).toNat (ringOf H1) ++ List.replicate (t (0, true, true)).toNat (ringOf H4)

end APFOccupant.Reduced
