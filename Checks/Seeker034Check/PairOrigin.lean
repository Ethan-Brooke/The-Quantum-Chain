import PairPaths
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
namespace Seeker.PairedRead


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

open APFOne.FirstPairRecord (rawJoint)

theorem freshGuard (V : LinksQ) (b : Bool) (m : Memory) (w : Word Fr gTwo gTwo)
    {y : StQ gTwo} (go : Executes stepQO w (loadAt flat V b m) y)
    (paid : charge w ⊆ keys) (fresh : y.1.1.1 (pairKey site) = false) :
    let j := y.1.1.2 site site
    gainPair false j = zeroJ ↔ j = zeroJ := by
  have r := SourceReach.relation (underBill V b m w go paid fresh) site
  generalize y.1.1.2 site site = u at r ⊢
  rcases u with ⟨a,t⟩
  change t = num (SourceReach.sgn b) a at r
  subst t
  cases b <;> simp [SourceReach.sgn,gainPair,zeroJ,Prod.ext_iff,Num4.ext_iff,num,cmul] <;> tauto

theorem splitInput (b : Bool) (m : Memory) :
    let j := rawJoint b
    roomOf j m = start site b m ∧
    Downstream.signal (start site b m) = TwoWays.jadd (piece true j) (piece false j) ∧
    piece true j = (if b then FieldNetwork.opposed (-2) 2 2 (-2)
      else FieldNetwork.opposed 2 2 2 2) ∧
    piece false j = (if b then FieldNetwork.opposed (-2) (-2) (-2) 2
      else FieldNetwork.opposed 2 (-2) 2 2) := by
  refine ⟨rfl,splitLaw _ _,?_⟩
  cases b <;> exact ⟨rfl,rfl⟩

theorem afterB (m : Memory) :
    let t := put relayLink (released true m)
    t.1.1.1 (pairKey site) = true ∧
    (t.1.1.2 site site).1 ≠ nilRow ∧ (t.1.1.2 site site).2 = nilRow ∧
    ¬ SourceReach.symmetric true t := by
  intro t
  have e : t.1.1.2 site site = initialPair true := by
    change (nextRoom (start site true m)).1.2 site site = _
    rw [(afterWriter _).1]
    change onlyAtJ site site (gainPair false (twiceQ relayLink (Coupling.source true) site site)) site site = _
    rw [firstTable]
    rfl
  refine ⟨(afterWriter _).2,by rw [e]; decide,by rw [e]; rfl,?_⟩
  intro h
  have eq := SourceReach.paired h site
  rw [e] at eq
  exact (by decide : (initialPair true).1 ≠ nilRow) (eq.mpr rfl)

end Seeker.PairedRead
