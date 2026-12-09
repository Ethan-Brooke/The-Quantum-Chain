import MatchDecision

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
namespace Seeker.ReturnForm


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

set_option maxHeartbeats 8200000
set_option maxRecDepth 64000

open Seeker.CommonFlight

open Seeker.SourceReach

open APFBridge
open APFOne.FirstPairRecord (rawJoint)
open PairedRead (roomOf kept observe)
open Seeker.CoreTest Seeker.ClosureTest

def col1 (L : LinksQ) := atHome L APFBridge.e1
def col2 (L : LinksQ) := atHome L APFBridge.e2

theorem mixHop (L : LinksQ) (k : Fin 3) (d : Num4) (f g : Field) :
    hop L k (mix d f g) = mix d (hop L k f) (hop L k g) := by
  funext p
  simp only [hop,tickThrough,mix,relayMix,powerMix]
  apply Num4.ext <;> simp [trueFrom,opOn,cmul,nadd]

theorem transfer (L : LinksQ) (d : Num4) :
    atHome L d = opOn (col1 L) (col2 L) d := by
  change roundTrip L (MarkGrid.onlyAt site d) site = _
  rw [expandAt]
  simp only [roundTrip,mixHop]
  rfl

theorem firstFormula (L : LinksQ) (m : Memory) :
    let u := col1 L
    let v := col2 L
    proj L (start site false m) = FieldNetwork.opposed
      (u.y+v.y) (u.z+v.z) (-u.r-v.r) (-u.x-v.x) ∧
    proj L (start site true m) = FieldNetwork.opposed
      (-u.y+v.y) (-u.z+v.z) (-u.r+v.r) (-u.x+v.x) := by
  intro u v
  constructor <;> unfold proj APFOne.FirstPairRecord.start <;> dsimp only <;>
    rw [bothRows,transfer,transfer] <;>
    apply Prod.ext <;> apply Num4.ext <;>
    simp [u,v,gainPair,FieldNetwork.opposed,rawJoint,TwoWays.pairOf,opOn,cmul,nadd] <;> ring

theorem repeatFormula (L : LinksQ) (s : Room) (a b c d : ℤ)
    (e : s.1.2 = FieldNetwork.launch a b c d) :
    let u := col1 L
    let v := col2 L
    proj L s = FieldNetwork.opposed
      (a*v.y-b*v.z) (a*v.z+b*v.y) (c*u.r-d*u.x) (c*u.x+d*u.r) := by
  intro u v
  unfold proj
  rw [e]
  unfold FieldNetwork.launch
  rw [bothRows,transfer,transfer]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [u,v,gainPair,FieldNetwork.opposed,opOn,cmul,nadd]

end Seeker.ReturnForm
