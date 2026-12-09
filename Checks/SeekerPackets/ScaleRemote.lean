import ScaleResult
import FieldContinuation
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
namespace Seeker.LinkedScale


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

theorem rotateAdd (r : ZMod 4) (a b : Num4) :
    iPow r (nadd a b) = nadd (iPow r a) (iPow r b) := by
  have e (u v : Num4) : iTurn (nadd u v) = nadd (iTurn u) (iTurn v) := by
    apply Num4.ext <;> simp [iTurn_apply,nadd] <;> ring
  exact (show ∀ t : ℕ, iTurn^[t] (nadd a b) = nadd (iTurn^[t] a) (iTurn^[t] b) from by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [Function.iterate_succ_apply',ih,e]) r.val

theorem relayAdd (a b : Num4) : relay (nadd a b) = nadd (relay a) (relay b) := by
  apply Num4.ext <;> simp [nadd,relay] <;> ring

theorem throughAdd (k : Fin 3) (L : V3 → ZMod 4) (F G : V3 → Num4) :
    tickThrough k L (fun q => nadd (F q) (G q)) =
      fun q => nadd (tickThrough k L F q) (tickThrough k L G q) := by
  funext q
  simp only [tickThrough,relayAdd,rotateAdd]
  rfl

theorem linkedAdd (k : Fin 3) (L : V3 → ZMod 4) (F G : JField) :
    tickSecondThrough k L (addField F G) =
      addField (tickSecondThrough k L F) (tickSecondThrough k L G) := by
  funext p q
  exact Prod.ext (congrFun (throughAdd k L (fun r => (F p r).1) (fun r => (G p r).1)) q)
    (congrFun (throughAdd k L (fun r => (F p r).2) (fun r => (G p r).2)) q)

theorem flightAdd (L : LinksQ) (F G : JField) :
    twiceQ L (addField F G) = addField (twiceQ L F) (twiceQ L G) := by
  simp only [twiceQ,passage,linkedAdd]

theorem flightScale (L : LinksQ) (n : Amp) (F : JField) :
    twiceQ L (field n F) = field n (twiceQ L F) := by
  simp only [twiceQ,passage,second]

def away : V3 := ⟨0,0,2⟩
def beacon := onlyAtJ site away (FieldNetwork.opposed 0 0 2 0)
def remote (u v : ℤ) := field (u,v) beacon

theorem disjoint (a d u v : ℤ) (p q : V3) :
    axis true a d p q = zeroJ ∨ remote u v p q = zeroJ := by
  by_cases e : p = site ∧ q = site
  · obtain ⟨rfl,rfl⟩ := e
    right
    simp [remote,field,beacon,onlyAtJ,show site ≠ away by decide,joint,num,cmul,zeroJ]
  · left
    simp [axis,FieldNetwork.launch,onlyAtJ,e,zeroJ]

set_option maxHeartbeats 9000000 in
theorem beaconRow :
    gainPair false (twiceQ relayLink beacon site site) = FieldNetwork.opposed 0 0 2 2 := by
  rfl

def prepared (s : Room) (a d u v : ℤ) :=
  combine (remote u v) (shiftGrid s (axis true a d))

theorem response (s : Room) (a d u v : ℤ) :
    Downstream.signal (prepared s a d u v) =
      FieldNetwork.opposed 0 0 (-2*a+2*d+(2*u-2*v)) (-2*a-2*d+(2*u+2*v)) := by
  change gainPair false (twiceQ relayLink (addField (FieldNetwork.launch 0 0 a d)
    (field (u,v) beacon)) site site) = _
  have dist (x y : TwoWays.Joint2) :
      gainPair false (TwoWays.jadd x y) = TwoWays.jadd (gainPair false x) (gainPair false y) := by
    simp [gainPair,TwoWays.jadd,nadd]
  rw [flightAdd,flightScale]
  unfold addField field
  rw [dist,CornerScalar.project,beaconRow,(transportTable 0 0 a d).2.2.1]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [gainPair,TwoWays.jadd,nadd,joint,num,cmul,FieldNetwork.opposed,FieldNetwork.back] <;> ring

theorem cancelsExactly (s : Room) (a d u v : ℤ) :
    Downstream.signal (prepared s a d u v) = zeroJ ↔ (a,d) = (u,v) := by
  rw [response]
  simp [FieldNetwork.opposed,zeroJ,Prod.ext_iff]
  omega

end Seeker.LinkedScale
