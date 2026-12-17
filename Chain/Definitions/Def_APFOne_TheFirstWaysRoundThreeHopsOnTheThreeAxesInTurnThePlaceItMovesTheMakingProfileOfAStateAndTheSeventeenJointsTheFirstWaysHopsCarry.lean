/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 752; research, record 196)
name: APFOne_TheFirstWaysRoundThreeHopsOnTheThreeAxesInTurnThePlaceItMovesTheMakingProfileOfAStateAndTheSeventeenJointsTheFirstWaysHopsCarry
title: The first way's round: three hops on the three axes in turn, the place it moves, the making profile of a
 state, and the seventeen joints the first way's hops carry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 07:47 Pacific: "Let's return to the grid". Auditor 178's obligation
 for the grid's end: an intrinsic place observation, signed moves on its classes, unit action and no wrap.
status: DEFINITIONS; research rows under record 196.
statement: (1) roundSign and roundSides: a round letter (i, b) is three hops of the first way on the second, third
 and first axes, with sides that move along f 0 = (1, 1, 1), f 1 = (1, 1, -1) or f 2 = (1, -1, 1), forward for b
 true and back for b false. (2) roundsRun: a run of rounds, the head taken last. (3) roundStep and roundBack: where
 a round takes a place, and back. (4) placeR: the first way's place after a run of rounds from the occupant. (5)
 reachProfile: at each place, whether a making of the first way runs, on some side, from a state the run reaches,
 read classically as a yes or a no. (6) roundOnProfile: a round letter acting on a profile. (7) roundCount: a run's
 count of round letters along each direction, forward less back, as the oriented multiplicity of its drawing. (8)
 seventeen: the seventeen joints the first way's hops carry the occupant's joint among.
note: The profile is the place object proposed for the grid's end: what the world lets run, not a coordinate read.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ATicksWayAndItsMakingAsAHopOfTheTiedGridARunOfHopsOfBothWaysAsAWordEachMakingWhereItsWayIsAndThatEveryMakingAlongItHasItsSideOpen
import Definitions.Def_APFPaper6_TiedGridSourceData
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6

namespace APFOne.Rounds

/-- 1. The sides of a round's three hops of the first way, on the axes the first way takes in turn from the
occupant's context (the second, the third, the first): a round letter `(i, true)` moves along `f i`, with
`f 0 = (1, 1, 1)`, `f 1 = (1, 1, -1)` and `f 2 = (1, -1, 1)`; `(i, false)` moves back along it. -/
def roundSign (h : Fin 3 × Bool) : Bool × Bool × Bool :=
  let t : Bool × Bool × Bool :=
    if h.1 = 0 then (true, true, true) else if h.1 = 1 then (true, false, true) else (false, true, true)
  if h.2 then t else (!t.1, !t.2.1, !t.2.2)

/-- 2. A round: three hops of the first way with those sides. -/
def roundSides (h : Fin 3 × Bool) : List (Bool × Bool) :=
  [(true, (roundSign h).1), (true, (roundSign h).2.1), (true, (roundSign h).2.2)]

/-- 3. A run of rounds, the head taken last. -/
def roundsRun : List (Fin 3 × Bool) → List (Bool × Bool)
  | [] => []
  | h :: w => roundsRun w ++ roundSides h

/-- 4. Where a round takes a place: one hop on the second axis, one on the third, one on the first. -/
def roundStep (h : Fin 3 × Bool) (q : V3) : V3 :=
  APFSib.ExitTwo.hopPlace 0 (roundSign h).2.2
    (APFSib.ExitTwo.hopPlace 2 (roundSign h).2.1 (APFSib.ExitTwo.hopPlace 1 (roundSign h).1 q))

/-- 5. The same hops taken back, in the reverse order. -/
def roundBack (h : Fin 3 × Bool) (q : V3) : V3 :=
  APFSib.ExitTwo.hopPlace 1 (!(roundSign h).1)
    (APFSib.ExitTwo.hopPlace 2 (!(roundSign h).2.1) (APFSib.ExitTwo.hopPlace 0 (!(roundSign h).2.2) q))

/-- 6. The place the first way is at after a run of rounds from the occupant at `p0`. -/
def placeR (p0 : V3) (w : List (Fin 3 × Bool)) : V3 :=
  (APFSib.MobiusOccupant.JointRuns.jointReach (APFOne.TiedHops.jointRunOf (0, 0) (roundsRun w)) (p0, p0)).1

/-- 7. The making profile after a run of rounds: at each place, whether a making of the first way, on some side,
runs from a state the run reaches from the occupant. Read classically, as a yes or a no. -/
noncomputable def reachProfile (p0 : V3) (w : List (Fin 3 × Bool)) : V3 → Bool := fun q =>
  @decide (∃ y : TiedGrid.St,
    Executes TiedGrid.step (APFOne.TiedHops.jointRunWord (0, 0) (p0, p0) (roundsRun w)).2 (TiedGrid.occ p0) y ∧
      ∃ s, TwoWaysGrid.openAt true q s y.2) (Classical.dec _)

/-- 8. A round letter acting on a profile: the profile read at the place the round came from. -/
def roundOnProfile (h : Fin 3 × Bool) (S : V3 → Bool) : V3 → Bool := fun q => S (roundBack h q)

/-- 9. A run's count of round letters: along each letter's direction, forward less back. -/
def roundCount (w : List (Fin 3 × Bool)) : Fin 3 → ℤ := fun i =>
  APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (i, true)

/-- 10. The seventeen joints a hop of the first way carries the occupant's joint among. -/
def seventeen : List TwoWays.Joint2 :=
  [(⟨-1, 0, 0, -1⟩, ⟨0, 0, 0, 0⟩), (⟨-1, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩), (⟨0, -1, -1, 0⟩, ⟨0, 0, 0, 0⟩),
    (⟨0, -1, 1, 0⟩, ⟨0, 0, 0, 0⟩), (⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, -1⟩), (⟨0, 0, 0, 0⟩, ⟨-1, 0, 0, 1⟩),
    (⟨0, 0, 0, 0⟩, ⟨0, -1, -1, 0⟩), (⟨0, 0, 0, 0⟩, ⟨0, -1, 1, 0⟩), (⟨0, 0, 0, 0⟩, ⟨0, 1, -1, 0⟩),
    (⟨0, 0, 0, 0⟩, ⟨0, 1, 1, 0⟩), (⟨0, 0, 0, 0⟩, ⟨1, 0, 0, -1⟩), (⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩),
    (⟨0, 0, 1, 0⟩, ⟨-1, 0, 0, 0⟩), (⟨0, 1, -1, 0⟩, ⟨0, 0, 0, 0⟩), (⟨0, 1, 1, 0⟩, ⟨0, 0, 0, 0⟩),
    (⟨1, 0, 0, -1⟩, ⟨0, 0, 0, 0⟩), (⟨1, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩)]

end APFOne.Rounds
