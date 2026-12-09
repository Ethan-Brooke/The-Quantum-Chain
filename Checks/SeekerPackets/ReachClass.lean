import ReachProbe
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

def emptyTop (F : JField) := ∀ q, (F site q).1 = nilRow

theorem upperGone (n : Amp) : emptyTop (field n unitField) := by
  intro q
  by_cases e : q = inlet <;>
    simp [field,unitField,onlyAtJ,e,dotJ,zeroJ,nilRow,joint,num,cmul]

theorem carryEmpty (F : JField) (k : Fin 3) (L : V3 → ZMod 4) (h : emptyTop F) :
    emptyTop (tickSecondThrough k L F) := by
  intro q
  have e : relay nilRow = ⟨0,0,0,0⟩ := rfl
  simp only [tickSecondThrough,tickThrough,h _,e,APFSib.Links.iPow_zero_num]
  rfl

theorem sourceTest (n : Amp) (nz : n ≠ (0,0)) (L : LinksQ) (m : Memory) :
    soloProfile (put L (launchOne n m)) :=
  ⟨rfl,upperGone n,inlet,(seedSolo n nz m).2⟩

theorem handoffTest (a : Bool) (L : LinksQ) (m : Memory) :
    soloProfile (put L (actual a m)) := by
  refine ⟨rfl,?_,site,(handoffSolo a m).1.2⟩
  change emptyTop (twiceQ (background a) (field seedGain unitField))
  unfold twiceQ passage
  repeat' apply carryEmpty
  exact upperGone seedGain

theorem noReplacement (V L : LinksQ) (b a : Bool) (m m' : Memory)
    (w : Word Fr gTwo gTwo) {y : StQ gTwo}
    (go : Executes stepQO w (loadAt flat V b m) y) (paid : charge w ⊆ keys)
    (C : NNReal) (n : Amp) (nz : n ≠ (0,0)) :
    let cl := APFB01.physicalClass (InClassQO C gTwo)
    cl y ≠ cl (put L (launchOne n m')) ∧ cl y ≠ cl (put L (actual a m')) :=
  ⟨classGap V b m w go paid (sourceTest n nz L m') C,
    classGap V b m w go paid (handoffTest a L m') C⟩

theorem afterRecord {g : Ctx} (x : StQ g) (w : Word Fr g gTwo)
    (prior : x.1.1.1 (pairKey site) = true) {y : StQ gTwo} (go : Executes stepQO w x y)
    (C : NNReal) {z : StQ gTwo} (blank : z.1.1.1 (pairKey site) = false) :
    APFB01.physicalClass (InClassQO C gTwo) y ≠ APFB01.physicalClass (InClassQO C gTwo) z := by
  intro same
  have e : InClassQO C gTwo y = InClassQO C gTwo z :=
    congrArg (Quot.lift (InClassQO C gTwo) (fun _ _ k => k)) same
  have t := (readIff C y).mpr (persistent w go _ prior)
  rw [e,readIff,blank] at t
  contradiction

end Seeker.SourceReach
