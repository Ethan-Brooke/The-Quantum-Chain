import MatchBase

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
namespace Seeker.ClosureTest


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
open Seeker.CoreTest


def atHome (L : LinksQ) (u : Num4) :=
  APFOne.Mirror.runThrough L six.1 (MarkGrid.onlyAt site u) site

def oppOut : Out site six := (⟨site,home⟩,false)
def oppEffect : Eff site := ⟨six,{oppOut}⟩
def port (L : LinksQ) := APFBridge.reading L six.1 site site false APFBridge.e2

theorem bothRows (L : LinksQ) (j : TwoWays.Joint2) :
    twiceQ L (onlyAtJ site site j) site site = (atHome L j.1,atHome L j.2) := by
  have l : (fun q => (onlyAtJ site site j site q).1) = MarkGrid.onlyAt site j.1 := by
    funext q
    by_cases e : q = site <;> simp [onlyAtJ,MarkGrid.onlyAt,e,zeroJ]
  have r : (fun q => (onlyAtJ site site j site q).2) = MarkGrid.onlyAt site j.2 := by
    funext q
    by_cases e : q = site <;> simp [onlyAtJ,MarkGrid.onlyAt,e,zeroJ]
  unfold atHome
  rw [← l,← r]
  rfl

def hop (L : LinksQ) (k : Fin 3) := tickThrough k (L k)
def roundTrip (L : LinksQ) (F : Field) : Field :=
  hop L 0 (hop L 2 (hop L 1 (hop L 0 (hop L 2 (hop L 1 F)))))

theorem scaleHome (L : LinksQ) (n : Amp) :
    atHome L (num n APFBridge.e2) = num n (atHome L APFBridge.e2) := by
  have e : MarkGrid.onlyAt site (num n APFBridge.e2) =
      fun q => num n (MarkGrid.onlyAt site APFBridge.e2 q) := by
    funext q
    by_cases h : q = site <;> simp [MarkGrid.onlyAt,h,num,cmul]
  change roundTrip L (MarkGrid.onlyAt site (num n APFBridge.e2)) site =
    num n (roundTrip L (MarkGrid.onlyAt site APFBridge.e2) site)
  rw [e]
  simp only [roundTrip,hop,LinkedScale.through]

theorem response (L : LinksQ) (s : Room) (a b : ℤ)
    (e : s.1.2 = FieldNetwork.launch a b 0 0) :
    let u := atHome L APFBridge.e2
    proj L s = FieldNetwork.opposed (a*u.y-b*u.z) (a*u.z+b*u.y) 0 0 := by
  intro u
  unfold proj
  rw [e]
  unfold FieldNetwork.launch
  rw [bothRows]
  have hi : (FieldNetwork.opposed a b 0 0).1 = num (a,b) APFBridge.e2 := by
    simp [FieldNetwork.opposed,num,cmul,APFBridge.e2]
  have lo : (FieldNetwork.opposed a b 0 0).2 = num (0,0) APFBridge.e2 := by
    simp [FieldNetwork.opposed,num,cmul,APFBridge.e2]
  rw [hi,lo,scaleHome,scaleHome]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [FieldNetwork.opposed,gainPair,num,cmul,u]

theorem portNorm (L : LinksQ) :
    port L = (atHome L APFBridge.e2).y ^ 2 + (atHome L APFBridge.e2).z ^ 2 := by
  change TurnRule3.weight (MarkWorld.partOn false (atHome L APFBridge.e2)) = _
  simp [TurnRule3.weight,MarkWorld.partOn]

theorem responseNorm (L : LinksQ) (s : Room) (a b : ℤ)
    (e : s.1.2 = FieldNetwork.launch a b 0 0) :
    TurnRule3.weight (proj L s).1 = (a^2 + b^2) * port L := by
  rw [response L s a b e,portNorm]
  simp [TurnRule3.weight,FieldNetwork.opposed]
  ring

end Seeker.ClosureTest
