import FlightOutput
import FlightEdge
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp emit landed transport analysed_by_flight)
open Seeker.RingTest Seeker.Core Seeker.Settled
open Seeker.Contact (pole Memory send sideIff)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond
  the_rule_for_the_first_way_carries_a_pair_as_a_pair
  the_rule_for_the_second_way_carries_a_pair_as_a_pair)
open Seeker.Origin
open Seeker.Ancestry
open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Return
open Seeker.FieldGate
open Seeker.Dispatch
open Seeker.Order
open Seeker.Interference
open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.MarkPhase
open Seeker.Coupling
open Seeker.Derivation
open Seeker.Downstream APFClosedWorld.Occupant
open Seeker.RowBridge
open Seeker.FieldNetwork
open Seeker.Arrival
open Seeker.Reuse
open Seeker.Cost
open Seeker.LinkedScale
namespace Seeker.SourceReach


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open APFOne.RelativeRecombination (shifted secondKnock original_second_knock_executes)


open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)

set_option maxHeartbeats 2400000
set_option maxRecDepth 64000

open Seeker.CommonFlight

/-- The earlier y,z mirror was diagonal at phase zero. Rotate the choice of
    plane to x,y, which exchanges the two first-way headings at that phase. -/
def plane (v : V3) : V3 := ⟨-v.x,-v.y,v.z⟩
def reflectRow (a : Fin 3) (f : Field) : Field :=
  fun p => MarkPhase.spin (a+1) (f (plane p))
def side (a : Fin 3) (F : JField) : JField := fun p q =>
  (MarkPhase.spin (a+1) (F p (plane q)).1, MarkPhase.spin (a+1) (F p (plane q)).2)
def inv (a : Fin 3) (F : JField) := MarkPhase.transpose (side a (MarkPhase.transpose F))

theorem nextAxis (a : Fin 3) (f : Field) :
    MarkGrid.tickField (a+1) (reflectRow a f) =
      reflectRow (a+1) (MarkGrid.tickField (a+1) f) := by
  funext p
  fin_cases a <;>
    norm_num [reflectRow,MarkPhase.spin,plane,MarkGrid.tickField,relay,MarkGrid.behind,
      MarkGrid.ahead,Fin.add_def,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

theorem flatStep (a : Fin 3) (F : JField) :
    tickFirstThrough (a+1) (flat (a+1)) (inv a F) =
    inv (a+1) (tickFirstThrough (a+1) (flat (a+1)) F) := by
  have plain (k : Fin 3) (G : JField) : tickFirstThrough k (flat k) G = tickFirst k G :=
    (APFSib.Links.at_even_links_each_ways_tick_through_links_is_its_tick _ _).2
  have sw (G : JField) : tickSecond (a+1) (side a G) = side (a+1) (tickSecond (a+1) G) := by
    funext p q
    exact Prod.ext (congrFun (nextAxis a (fun u => (G p u).1)) q)
      (congrFun (nextAxis a (fun u => (G p u).2)) q)
  rw [plain,plain]
  unfold inv
  rw [MarkPhase.transFirst,sw,MarkPhase.transSecond]

theorem rowTable (a : Fin 3) (F : JField) (p q : V3) :
    inv a F p q =
      let j := F (plane p) q
      if a = 0 then (j.2,j.1)
      else if a = 1 then (num (0,1) j.2,num (0,-1) j.1)
      else (j.1,num (-1,0) j.2) := by
  fin_cases a <;> apply Prod.ext <;> apply Num4.ext <;>
    norm_num [inv,side,MarkPhase.transpose,swapJ,MarkPhase.spin,num,cmul,Fin.add_def]

theorem withAnySecond (a k : Fin 3) (L : V3 → ZMod 4) (F : JField) :
    tickSecondThrough k L (inv a F) = inv a (tickSecondThrough k L F) := by
  funext p q
  rw [rowTable a (tickSecondThrough k L F)]
  fin_cases a <;> simp only [tickSecondThrough,rowTable,Fin.reduceFinMk,Fin.isValue,
      show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide,↓reduceIte,LinkedScale.through]

theorem commonKnock (a : Fin 3) (F : JField) :
    inv a (turnField F) = turnField (inv a F) := by
  funext p q
  fin_cases a <;> apply Prod.ext <;> apply Num4.ext <;>
    norm_num [rowTable,turnField,turnJ,turnInPlace,qmul,uTurn,num,cmul]

theorem knockScale (n : Amp) (F : JField) :
    turnField (field n F) = field n (turnField F) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,qmul,uTurn,field,joint,num,cmul] <;> ring

end Seeker.SourceReach
