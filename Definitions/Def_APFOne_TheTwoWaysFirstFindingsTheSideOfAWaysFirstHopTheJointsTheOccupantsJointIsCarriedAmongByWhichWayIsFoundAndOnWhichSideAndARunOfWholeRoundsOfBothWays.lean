/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 764; research, record 196)
name: APFOne_TheTwoWaysFirstFindingsTheSideOfAWaysFirstHopTheJointsTheOccupantsJointIsCarriedAmongByWhichWayIsFoundAndOnWhichSideAndARunOfWholeRoundsOfBothWays
title: The two ways' first findings: the side of a way's first hop in a run, the joints the occupant's joint is
 carried among, by which way has been found and on which side, and a run of whole rounds of both ways
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 20:57 Pacific: "You pick it based on priorities and Best practice",
 on going to item 3 of this seat's order of 20:31: call 7, Auditor 173, and the grid's end for the second way and
 for both ways (MSG 442, section 4).
status: DEFINITIONS; research rows under record 196.
statement: (1) firstSideOf: the side of a way's first hop in a run of hops of both ways, if it hops. (2) foundFirst:
 for each side, the eight joints the occupant's joint is carried among once the first way has been found on that
 side and the second not. (3) foundSecond: the same with the ways exchanged. (4) foundBoth: the sixteen joints once
 both ways have been found. (5) roundHops: a way's round letter as its three hops. (6) roundsOf: a run of whole
 rounds of both ways, in the order taken.
note: The lists are data found by script from the tied grid's own hops (pass 752's carriedFirst and carriedSecond);
 the theorems check them. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheFirstWaysRoundThreeHopsOnTheThreeAxesInTurnThePlaceItMovesTheMakingProfileOfAStateAndTheSeventeenJointsTheFirstWaysHopsCarry

set_option autoImplicit false

open APFPaper6

namespace APFOne.Findings

/-- 1. The side of way `b`'s first hop in a run of hops of both ways, if it hops at all. -/
def firstSideOf (b : Bool) (r : List (Bool × Bool)) : Option Bool :=
  (r.find? (fun h => h.1 == b)).map Prod.snd

/-- 2. The eight joints the occupant's joint is carried among once the first way has been found on side `s` and
the second way not yet. -/
def foundFirst : Bool → List TwoWays.Joint2
  | true => [
    (⟨0, -1, 1, 0⟩, ⟨0, 0, 0, 0⟩), (⟨0, 0, 0, 0⟩, ⟨0, -1, 1, 0⟩), (⟨1, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩),
    (⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, -1⟩), (⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩), (⟨0, 0, 0, 0⟩, ⟨0, 1, -1, 0⟩),
    (⟨0, 1, -1, 0⟩, ⟨0, 0, 0, 0⟩), (⟨-1, 0, 0, -1⟩, ⟨0, 0, 0, 0⟩)]
  | false => [
    (⟨-1, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩), (⟨0, 0, 0, 0⟩, ⟨1, 0, 0, -1⟩), (⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 1⟩),
    (⟨0, 1, 1, 0⟩, ⟨0, 0, 0, 0⟩), (⟨0, 0, 0, 0⟩, ⟨0, -1, -1, 0⟩), (⟨0, -1, -1, 0⟩, ⟨0, 0, 0, 0⟩),
    (⟨0, 0, 0, 0⟩, ⟨0, 1, 1, 0⟩), (⟨1, 0, 0, -1⟩, ⟨0, 0, 0, 0⟩)]

/-- 3. The eight joints once the second way has been found on side `t` and the first way not yet. -/
def foundSecond : Bool → List TwoWays.Joint2
  | true => [
    (⟨0, 1, 0, 0⟩, ⟨-1, 0, 0, 0⟩), (⟨0, 0, 0, 1⟩, ⟨0, 0, -1, 0⟩), (⟨-1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩),
    (⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩), (⟨0, 0, -1, 0⟩, ⟨0, 0, 0, -1⟩), (⟨0, 0, 0, -1⟩, ⟨0, 0, 1, 0⟩),
    (⟨0, -1, 0, 0⟩, ⟨1, 0, 0, 0⟩), (⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩)]
  | false => [
    (⟨1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩), (⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 1⟩), (⟨0, 0, 1, 0⟩, ⟨0, 0, 0, -1⟩),
    (⟨0, -1, 0, 0⟩, ⟨-1, 0, 0, 0⟩), (⟨0, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩), (⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩),
    (⟨0, 0, 0, -1⟩, ⟨0, 0, -1, 0⟩), (⟨-1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩)]

/-- 4. The sixteen joints once both ways have been found. -/
def foundBoth : List TwoWays.Joint2 := [
    (⟨0, 0, 0, -2⟩, ⟨0, 0, 0, 0⟩), (⟨0, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩), (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, -2⟩),
    (⟨2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩), (⟨0, 0, -2, 0⟩, ⟨0, 0, 0, 0⟩), (⟨-2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩),
    (⟨0, 0, 0, 0⟩, ⟨2, 0, 0, 0⟩), (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 2⟩), (⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 0⟩),
    (⟨0, 0, 0, 0⟩, ⟨0, 0, -2, 0⟩), (⟨0, -2, 0, 0⟩, ⟨0, 0, 0, 0⟩), (⟨0, 0, 0, 2⟩, ⟨0, 0, 0, 0⟩),
    (⟨0, 0, 0, 0⟩, ⟨-2, 0, 0, 0⟩), (⟨0, 2, 0, 0⟩, ⟨0, 0, 0, 0⟩), (⟨0, 0, 0, 0⟩, ⟨0, -2, 0, 0⟩),
    (⟨0, 0, 0, 0⟩, ⟨0, 0, 2, 0⟩)]

/-- 5. A way's round letter as its three hops, with the sides of pass 752's round. -/
def roundHops (b : Bool) (h : Fin 3 × Bool) : List (Bool × Bool) :=
  [(b, (APFOne.Rounds.roundSign h).1), (b, (APFOne.Rounds.roundSign h).2.1), (b, (APFOne.Rounds.roundSign h).2.2)]

/-- 6. A run of whole rounds of both ways, in the order taken: each entry a way and one of its round letters. -/
def roundsOf : List (Bool × Fin 3 × Bool) → List (Bool × Bool)
  | [] => []
  | h :: w => roundHops h.1 h.2 ++ roundsOf w

end APFOne.Findings
