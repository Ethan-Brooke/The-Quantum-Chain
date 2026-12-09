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

set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

theorem flatAgainValue :
    gainPair false (twiceQ flat (onlyAtJ site site
      (CornerScalar.joint zeroGain TwoWays.singlet)) site site) =
      CornerScalar.joint (-16,0) TwoWays.singlet := by rfl

theorem flatContinues (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (a : Bool) (m : Memory) :
    InClassQO C gTwo (loadAt flat flat a m) ⟨gTwo,twice⟩ ∧
    ∃ y, Executes stepQO trial (put flat (flatFinish m)) y ∧ met C hr hq y := by
  let x := flatFinish m
  let s := cutQ flat x
  let z := act (writer site) s
  have field : x.1.2 = onlyAtJ site site (CornerScalar.joint zeroGain TwoWays.singlet) := by
    change CornerScalar.field zeroGain (onlyAtJ site site TwoWays.singlet) = _
    rw [CornerScalar.localized]
  have guard : gainPair false (s.1.2 site site) ≠ zeroJ := by
    change gainPair false (twiceQ flat x.1.2 site site) ≠ zeroJ
    rw [field,flatAgainValue]
    decide
  have paid : z.1.1 (pairKey site) = true := by
    change Function.update s.1.1 (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  have srv := (FullLinkedService.service_iff C hc hr s).mpr guard
  have go : Executes stepQO trial (put flat x) (put flat (ServingMotion.finish z)) :=
    (executes_append stepQO motion (writeServe site) _ _).mpr
      ⟨_,motionRun flat x,_,⟨guard,rfl⟩,_,⟨paid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  refine ⟨⟨⟨_,(executes_append stepQO trial trial _ _).mpr
    ⟨_,(flatService C hc hr a m).1,go⟩⟩,?_⟩,_,go,resultTransfer C hr hq _ srv.2.2.2.2.2.1⟩
  change calibration gTwo (charge twice) ≤ _
  rw [priceTwice.1]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.Downstream
