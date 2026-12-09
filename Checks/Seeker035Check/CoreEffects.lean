import CoreBridge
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
namespace Seeker.CoreTest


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

open Seeker.SourceReach

open APFBridge

def zeroTicks : Meas := ⟨[],by simp [NoMake]⟩
def firstY : Meas := ⟨[.tick 1],by simp [NoMake]⟩
def out0 : Out site zeroTicks := (⟨site,Finset.mem_singleton_self site⟩,true)
def out1 : Out site firstY :=
  (⟨MarkGrid.ahead 1 site,Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨site,Finset.mem_singleton_self _,rfl⟩)⟩,true)

def e0 : Eff site := ⟨zeroTicks,{out0}⟩
def eY : Eff site := ⟨firstY,{out1}⟩
def eP : Eff site := ⟨six,{outP}⟩

theorem rawRows :
    APFBridge.row relayLink zeroTicks.1 site out0.1.1 out0.2 = ![1,0] ∧
    APFBridge.row relayLink firstY.1 site out1.1.1 out1.2 = ![1,Complex.I] ∧
    APFBridge.row relayLink six.1 site outP.1.1 outP.2 =
      ![(-2 : ℂ)-2*Complex.I,(-2 : ℂ)-2*Complex.I] := by
  have a : APFBridge.row relayLink zeroTicks.1 site out0.1.1 out0.2 =
      ![cpart true ⟨1,0,0,0⟩,cpart true ⟨0,0,1,0⟩] := rfl
  have b : APFBridge.row relayLink firstY.1 site out1.1.1 out1.2 =
      ![cpart true ⟨1,0,0,0⟩,cpart true ⟨0,1,0,0⟩] := rfl
  have c : APFBridge.row relayLink six.1 site outP.1.1 outP.2 =
      ![cpart true ⟨-2,-2,4,0⟩,cpart true ⟨-2,-2,0,0⟩] := rfl
  rw [a,b,c]
  norm_num [cpart,Complex.ext_iff,funext_iff,Fin.forall_fin_two]

theorem effectEntry (m : Meas) (o : Out site m) (i j : Fin 2) :
    effOf relayLink site ⟨m,{o}⟩ i j =
      ((1 / (2 : ℝ)^APFBridge.ticks m.1 : ℝ) : ℂ) *
        (star (APFBridge.row relayLink m.1 site o.1.1 o.2 i) *
          APFBridge.row relayLink m.1 site o.1.1 o.2 j) := by
  simp [effOf,outer]

end Seeker.CoreTest
