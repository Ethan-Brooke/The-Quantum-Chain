/-
APF Foundation Ledger — definition node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 734; research, record 196)
name: APFOne_ATicksWayAndItsMakingAsAHopOfTheTiedGridARunOfHopsOfBothWaysAsAWordEachMakingWhereItsWayIsAndThatEveryMakingAlongItHasItsSideOpen
title: A way's tick and its making as a hop of the tied grid; a run of hops of both ways as a word, each making where
 its way is; and that every making along it has its side open
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 12:50 Pacific: "yes", to start B29a (TARGET by the builder, B29, 12:01:
 step 1, the moves on the tied grid, two ways). The tied grid (APFPaper6.TiedGrid) is the one world's grid; the hops
 of either way on the joint field are packet 29's (row 1546); the one-way form is Sib's exit (ii) packet (row 1585).
status: SUPPLIED definitions; no claim.
statement: nextCtx (the context after a way's tick); tickOf (a way's tick as a fragment of the tied grid); axisAfter
 (a way's axis after its tick); movePair (where a hop of a way takes the pair of places); placeOf (a way's place in
 a pair); hopWordT (one hop of a way as a word: its tick, then its making); jointRunWord (a run of hops of both ways
 as a word); jointRunOf (the same run as packet 29's list); jointAxesFrom (the tied grid's own ticks, given which
 way ticks each time); carriedBy (what a hop of a way makes of a joint at one pair of places); AllOpenJ (along the
 run, what each hop carries is not the joint of nothing); noJField (the joint field of nothing).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AHopOfEitherWayOnTheJointFieldARunOfHopsOfBothWaysItsJointFieldThePairOfPlacesItReachesAndWhatItCarries
import Definitions.Def_APFSib_ARunOfHopsAsAWordOfTheGridWorldATickThenAMakingPerHopThePlaceEachMakingIsAtAndThatEveryMakingAlongItHasItsSideOpen

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFPaper6.TiedGrid

namespace APFOne.TiedHops

/-- 1. The context after a way's tick: that way's axis moved on one, the other's left. -/
def nextCtx : Bool → Ctx → Ctx
  | true, c => (c.1 + 1, c.2)
  | false, c => (c.1, c.2 + 1)

/-- 2. A way's tick as a fragment of the tied grid. -/
def tickOf : (w : Bool) → (c : Ctx) → Fr c (nextCtx w c)
  | true, c => Fr.tick1 c
  | false, c => Fr.tick2 c

/-- 3. A way's axis after its tick. -/
def axisAfter : Bool → Ctx → Fin 3
  | true, c => c.1 + 1
  | false, c => c.2 + 1

/-- 4. Where a hop of a way takes a pair of places: that way's place along the axis, ahead on the side with it and
behind on the side against it; the other way's place stays. -/
def movePair : Bool → Fin 3 → Bool → V3 × V3 → V3 × V3
  | true, k, s, c => (APFSib.ExitTwo.hopPlace k s c.1, c.2)
  | false, k, s, c => (c.1, APFSib.ExitTwo.hopPlace k s c.2)

/-- 5. A way's place in a pair of places. -/
def placeOf : Bool → V3 × V3 → V3
  | true, c => c.1
  | false, c => c.2

/-- 6. One hop of a way as a word of the tied grid from context `c`: the way's tick, then its making on side `s` at
the place `p`. -/
def hopWordT (w : Bool) (c : Ctx) (p : V3) (s : Bool) : Word Fr c (nextCtx w c) :=
  Word.cons (tickOf w c) (Word.cons (Fr.mk (nextCtx w c) w p s) (Word.nil (nextCtx w c)))

/-- 7. A run of hops of both ways as a word of the tied grid from context `c` and pair of places `o`, given each
hop's way and side: one hop word per hop, each making at the place its way's hop reaches, each way's axis following
its own ticks. -/
def jointRunWord : (c : Ctx) → V3 × V3 → List (Bool × Bool) → WordFrom Fr c
  | c, _, [] => ⟨c, Word.nil c⟩
  | c, o, h :: r =>
      ⟨(jointRunWord (nextCtx h.1 c) (movePair h.1 (axisAfter h.1 c) h.2 o) r).1,
        Word.cons (tickOf h.1 c)
          (Word.cons (Fr.mk (nextCtx h.1 c) h.1 (placeOf h.1 (movePair h.1 (axisAfter h.1 c) h.2 o)) h.2)
            (jointRunWord (nextCtx h.1 c) (movePair h.1 (axisAfter h.1 c) h.2 o) r).2)⟩

/-- 8. The same run as packet 29's list of ways, axes and sides. -/
def jointRunOf : Ctx → List (Bool × Bool) → List (Bool × Fin 3 × Bool)
  | _, [] => []
  | c, h :: r => (h.1, axisAfter h.1 c, h.2) :: jointRunOf (nextCtx h.1 c) r

/-- 9. The tied grid's own ticks from context `c`, given which way ticks each time, as packet 29's list of ways and
axes. -/
def jointAxesFrom : Ctx → List Bool → List (Bool × Fin 3)
  | _, [] => []
  | c, w :: ws => (w, axisAfter w c) :: jointAxesFrom (nextCtx w c) ws

/-- 10. What a hop of a way makes of a joint held at one pair of places. -/
def carriedBy : Bool → Bool → TwoWays.Joint2 → TwoWays.Joint2
  | true, s, J => APFSib.MobiusOccupant.JointRuns.carriedFirst s J
  | false, s, J => APFSib.MobiusOccupant.JointRuns.carriedSecond s J

/-- 11. Along the run, each making's side is open: what each hop carries is not the joint of nothing. -/
def AllOpenJ : TwoWays.Joint2 → List (Bool × Bool) → Prop
  | _, [] => True
  | J, h :: r => carriedBy h.1 h.2 J ≠ TwoWaysGrid.zeroJ ∧ AllOpenJ (carriedBy h.1 h.2 J) r

/-- 12. The joint field that holds nothing at every pair of places. -/
def noJField : TwoWaysGrid.JField := fun _ _ => TwoWaysGrid.zeroJ

end APFOne.TiedHops
