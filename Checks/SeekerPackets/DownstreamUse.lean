import DownstreamProfile
import DownstreamService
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
namespace Seeker.Downstream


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

abbrev endpoint (m : Memory) (a : Bool) := put relayLink (released a m)

theorem reaches (C : NNReal) (hc : 1 ≤ C) (a : Bool) (m : Memory) :
    Executes stepQO trial (loadAt flat relayLink a m) (endpoint m a) :=
  (works C hc (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc)
    (Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc)
    _ (firstLive a m)).1

theorem carriedForward (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    memoryEq (endpoint m false) (endpoint m true) :=
  memoryRun trial (x := loadAt flat relayLink false m) (y := loadAt flat relayLink true m) ⟨rfl,rfl⟩ (reaches C hc false m) (reaches C hc true m)

theorem separated (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    APFB01.physicalClass (InClassQO C gTwo) (endpoint m false) ≠
    APFB01.physicalClass (InClassQO C gTwo) (endpoint m true) := by
  let admits : APFB01.PhysicalState (InClassQO C gTwo) → Prop := Quot.lift
    (fun x => InClassQO C gTwo x sameWord.val)
    (fun _ _ eq => congrFun eq _)
  intro eq
  have claim : InClassQO C gTwo (endpoint m false) sameWord.val =
      InClassQO C gTwo (endpoint m true) sameWord.val := congrArg admits eq
  have bad := (secondAdmission C hc true m).mp (claim.mp ((secondAdmission C hc false m).mpr rfl))
  cases bad

theorem loopFromUse (C : NNReal) (hc : 1 ≤ C) (m : Memory) : OddLoop relayLink :=
  (downstreamNeedsTurn trial flat relayLink m (reaches C hc false m)
    (reaches C hc true m) C id (separated C hc m)).resolve_left noTurn

theorem noSharedTarget (C : NNReal) (hc : 1 ≤ C) (m : Memory)
    (goal : APFB01.PhysicalState (InClassQO C gTwo)) :
    ¬ ∀ a, APFB01.physicalClass (InClassQO C gTwo) (endpoint m a) = goal := by
  intro e
  exact separated C hc m ((e false).trans (e true).symm)

theorem noSuccessfulDecoder (C : NNReal) (hc : 1 ≤ C) (m : Memory)
    (hq : RespectsQ C) (w : Word Fr gTwo gTwo) (y : Bool → StQ gTwo)
    (runsBoth : ∀ a, Executes stepQO w (endpoint m a) (y a)) :
    ¬ ∃ f : (QTask C hq → Bool) → Bool, ∀ a, f (fun t =>
      t.val (APFB01.physicalClass (InClassQO C gTwo) (y a))) = a := by
  rintro ⟨f,h⟩
  have mem := memoryRun w (carriedForward C hc m) (runsBoth false) (runsBoth true)
  have e := funext (allTasks C hq (y false) (y true) mem.1 mem.2)
  exact Bool.noConfusion ((h false).symm.trans ((congrArg f e).trans (h true)))

theorem singleBill (C : NNReal) (hc : 1 ≤ C) (a : Bool) (m : Memory) :
    InClassQO C gTwo (loadAt flat relayLink a m) ⟨gTwo,twice⟩ ↔ a = false := by
  constructor
  · rintro ⟨⟨v,run⟩,_⟩
    obtain ⟨u,r,s⟩ := (executes_append stepQO trial trial _ _).mp run
    have eq := uniqueQ trial r (reaches C hc a m)
    subst u
    exact (secondLive a m).mp (mustOpen (released a m) s)
  · intro live
    have ok := works C hc (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc)
      (Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc)
      _ ((secondLive a m).mpr live)
    refine ⟨⟨_,(executes_append stepQO trial trial _ _).mpr ⟨_,reaches C hc a m,ok.1⟩⟩,?_⟩
    change calibration gTwo (charge twice) ≤ _
    rw [priceTwice.1]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.Downstream
