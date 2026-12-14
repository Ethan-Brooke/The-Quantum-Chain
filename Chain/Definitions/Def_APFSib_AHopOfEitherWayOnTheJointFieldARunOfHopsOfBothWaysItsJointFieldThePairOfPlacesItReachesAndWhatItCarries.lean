/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_AHopOfEitherWayOnTheJointFieldARunOfHopsOfBothWaysItsJointFieldThePairOfPlacesItReachesAndWhatItCarries
title: A hop of either way on the joint field; a run of hops of both ways, its joint field, the pair of places it
 reaches and what it carries
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 19:46: "Yes", to this seat's question of 19:42 (the joint field as runs of both
 ways next, then a tee-up of record 156's exit (ii)). Used: the joint field and each way's tick (APFPaper6.TwoWaysGrid:
 JField, tickFirst, tickSecond, swapJ); the grid world (APFPaper6.MarkGrid: ahead, behind); the relay and the side
 kept (APFPaper6.MarkWorld); this packet's twenty-eighth definition file (hop, reach). Basis line: built against
 master 76b2c9b, BASIS 58; no counted end imports it.
status: SUPPLIED definitions; nothing here is an input or a claim.
statement: hopFirst and hopSecond (each way's hop on the joint field), hopJ (a hop of either way), tickJ (a tick of
 either way), jointRunField (a run of hops of both ways), jointTicks (ticks of both ways), jointRunsAlong (every run
 of hops along ticks of both ways), jointReach (where a run takes a pair of places), carriedFirst, carriedSecond
 and jointCarried (what hops make of a joint held at one pair of places), hopsOf (one way's hops in a run).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AHopOfAWaysFieldARunOfHopsItsFieldWhereItReachesWhatItCarriesItsDrawingAndTicksAlongAListOfAxes
import Definitions.Def_APFPaper6_TheTieAsAWord

set_option autoImplicit false

namespace APFSib.MobiusOccupant.JointRuns

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWaysGrid APFSib.MobiusOccupant.SumOverRuns

/-- 1. A hop of the first way on the joint field: each of the first way's parts hops, read through the exchange
of the ways. -/
def hopFirst (k : Fin 3) (s : Bool) (Ψ : JField) : JField := fun p q =>
  swapJ (hop k s (fun p' => (swapJ (Ψ p' q)).1) p, hop k s (fun p' => (swapJ (Ψ p' q)).2) p)

/-- 2. A hop of the second way on the joint field: each of the second way's parts hops. -/
def hopSecond (k : Fin 3) (s : Bool) (Ψ : JField) : JField := fun p q =>
  (hop k s (fun q' => (Ψ p q').1) q, hop k s (fun q' => (Ψ p q').2) q)

/-- 3. A hop of either way: which way (true the first), the axis and the side. -/
def hopJ (h : Bool × Fin 3 × Bool) : JField → JField :=
  if h.1 then hopFirst h.2.1 h.2.2 else hopSecond h.2.1 h.2.2

/-- 4. A tick of either way: which way (true the first) and the axis. -/
def tickJ (t : Bool × Fin 3) : JField → JField := if t.1 then tickFirst t.2 else tickSecond t.2

/-- 5. The joint field of a run of hops of both ways, the first first. -/
def jointRunField : List (Bool × Fin 3 × Bool) → JField → JField
  | [], Ψ => Ψ
  | h :: r, Ψ => jointRunField r (hopJ h Ψ)

/-- 6. Ticks of both ways, the first first. -/
def jointTicks : List (Bool × Fin 3) → JField → JField
  | [], Ψ => Ψ
  | t :: ts, Ψ => jointTicks ts (tickJ t Ψ)

/-- 7. The runs of hops along a list of ticks of both ways: each tick taken on either side. -/
def jointRunsAlong : List (Bool × Fin 3) → List (List (Bool × Fin 3 × Bool))
  | [] => [[]]
  | t :: ts => (jointRunsAlong ts).map (fun r => (t.1, t.2, true) :: r) ++
      (jointRunsAlong ts).map (fun r => (t.1, t.2, false) :: r)

/-- 8. Where a run of hops of both ways takes a pair of places: each hop moves its own way's place. -/
def jointReach : List (Bool × Fin 3 × Bool) → V3 × V3 → V3 × V3
  | [], c => c
  | h :: r, c => jointReach r (if h.1 then ((if h.2.2 then ahead h.2.1 c.1 else behind h.2.1 c.1), c.2)
      else (c.1, (if h.2.2 then ahead h.2.1 c.2 else behind h.2.1 c.2)))

/-- 9. What a hop of the first way makes of a joint held at one pair of places. -/
def carriedFirst (s : Bool) (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  swapJ (APFPaper6.MarkWorld.partOn s (APFPaper6.MarkWorld.relay (swapJ J).1),
    APFPaper6.MarkWorld.partOn s (APFPaper6.MarkWorld.relay (swapJ J).2))

/-- 10. What a hop of the second way makes of a joint held at one pair of places. -/
def carriedSecond (s : Bool) (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  (APFPaper6.MarkWorld.partOn s (APFPaper6.MarkWorld.relay J.1),
    APFPaper6.MarkWorld.partOn s (APFPaper6.MarkWorld.relay J.2))

/-- 11. What a run of hops of both ways makes of a joint held at one pair of places. -/
def jointCarried : List (Bool × Fin 3 × Bool) → APFPaper6.TwoWays.Joint2 → APFPaper6.TwoWays.Joint2
  | [], J => J
  | h :: r, J => jointCarried r (if h.1 then carriedFirst h.2.2 J else carriedSecond h.2.2 J)

/-- 12. The hops of one way in a run of hops of both ways, in order. -/
def hopsOf (w : Bool) (r : List (Bool × Fin 3 × Bool)) : List (Fin 3 × Bool) :=
  r.filterMap (fun h => if h.1 = w then some h.2 else none)

end APFSib.MobiusOccupant.JointRuns
