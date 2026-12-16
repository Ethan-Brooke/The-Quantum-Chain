/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 765; research, record 196)
name: APFOne_RoundsOfBothWaysAfterAnOpeningThatFindsThemOnOppositeSidesThePairOfPlacesThePairOfMakingProfilesARoundLetterOnItAndTheCounts
title: Rounds of both ways after an opening that finds them on opposite sides: the pair of places, the pair of making
 profiles, a round letter acting on it, and the counts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 21:07 Pacific: "pfoeed" (read as "proceed"), on this seat's next step
 of 21:08: the place object for the grid's end for both ways (MSG 452).
status: DEFINITIONS; research rows under record 196.
statement: (1) wayOf: a letter's way, the first for indices 0 to 2 and the second for 3 to 5. (2) letterOf: its round
 letter. (3) opening: a round of the first way forward and back on the first direction, then a round of the second
 way back and forward on it, which finds the two ways on opposite sides and leaves both where they began. (4) bothRun:
 a run of round letters of both ways after it, the head taken last. (5) placesB: the pair of places reached. (6)
 profileB: for each way, at each place, whether a making of that way runs, on some side, from the state reached,
 read classically. (7) hopB: a round letter acting on a pair of profiles, moving its own way's profile only. (8)
 countB: a run's count of round letters, forward less back, as the oriented multiplicity of its drawing.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheTwoWaysFirstFindingsTheSideOfAWaysFirstHopTheJointsTheOccupantsJointIsCarriedAmongByWhichWayIsFoundAndOnWhichSideAndARunOfWholeRoundsOfBothWays

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6

namespace APFOne.BothRounds

/-- 1. A letter's way: the first way for indices 0, 1 and 2, the second for 3, 4 and 5. -/
def wayOf (i : Fin 6) : Bool := decide (i.val < 3)

/-- 2. A letter's round letter: its direction among the three, and forward or back. -/
def letterOf (h : Fin 6 × Bool) : Fin 3 × Bool := (⟨h.1.val % 3, Nat.mod_lt _ (by decide)⟩, h.2)

/-- 3. The opening: the first way's round along the first direction, forward then back, then the second way's,
back then forward. -/
def opening : List (Bool × Bool) :=
  APFOne.Findings.roundHops true (0, true) ++ APFOne.Findings.roundHops true (0, false) ++
    APFOne.Findings.roundHops false (0, false) ++ APFOne.Findings.roundHops false (0, true)

/-- 4. A run of round letters of both ways, the head taken last. -/
def bothRun : List (Fin 6 × Bool) → List (Bool × Bool)
  | [] => []
  | h :: w => bothRun w ++ APFOne.Findings.roundHops (wayOf h.1) (letterOf h)

/-- 5. The pair of places reached from the occupant at `p0`, after the opening and the run. -/
def placesB (p0 : V3) (w : List (Fin 6 × Bool)) : V3 × V3 :=
  APFSib.MobiusOccupant.JointRuns.jointReach (APFOne.TiedHops.jointRunOf (0, 0) (opening ++ bothRun w)) (p0, p0)

/-- 6. The pair of making profiles: for each way, at each place, whether a making of that way runs, on some side,
from a state the opening and the run reach from the occupant. Read classically. -/
noncomputable def profileB (p0 : V3) (w : List (Fin 6 × Bool)) : Bool → V3 → Bool := fun b q =>
  @decide (∃ y : TiedGrid.St,
    Executes TiedGrid.step (APFOne.TiedHops.jointRunWord (0, 0) (p0, p0) (opening ++ bothRun w)).2
      (TiedGrid.occ p0) y ∧ ∃ s, TwoWaysGrid.openAt b q s y.2) (Classical.dec _)

/-- 7. A round letter acting on a pair of profiles: its own way's profile read where the round came from; the other
way's left as it is. -/
def hopB (h : Fin 6 × Bool) (S : Bool → V3 → Bool) : Bool → V3 → Bool := fun b q =>
  if b = wayOf h.1 then S b (APFOne.Rounds.roundBack (letterOf h) q) else S b q

/-- 8. A run's count of round letters: along each of the six, forward less back. -/
def countB (w : List (Fin 6 × Bool)) : Fin 6 → ℤ := fun i =>
  APFOriented.omult APFOriented.hopBack (APFOriented.runDrawing w) (i, true)

end APFOne.BothRounds
