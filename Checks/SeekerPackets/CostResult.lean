import CostService
import CostGrowth
import Definitions.Def_APFSib_ATallyOfUnitWaysOnAJointEachACornerAndTheModulatorsTwoOutputsItsNumberATableOnPairsSummedOverTwoTalliesAndTheProductOfTwoUnitWays
import Theorems.Thm_APFSib_the_score_of_two_tallies_of_unit_ways_summed_over_pairs_is_the_product_of_their_numbers_part_by_part_with_itself_it_is_the_weight_and_the_number_is_all_that_the_score_can_tell
import Definitions.Def_APFB07a_ProtocolBinding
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
namespace Seeker.Cost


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

open APFSib.UnitWays APFSib.JointWays APFSib.TallyThm

/-- Full two-service histories followed by a common finite sequence of ordinary delays.
The budget N here is a test for a representation. It is independent of the record cap. -/
theorem serviceBeyond (C : NNReal) (hc : 1 ≤ C) (m : Memory) (b : Bool)
    (k : ℤ) (hk : 0 < k) (N : ℕ) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    let tail := List.replicate N true
    let z := finishAll tail (finalRoom b m)
    let w := (schedule 0 b).append (plan tail)
    Executes stepQO w (loadAt flat relayLink true m) (put relayLink z) ∧
    InClassQO C gTwo (loadAt flat relayLink true m) ⟨gTwo,w⟩ ∧
    met C hr hq (put relayLink (firstEnd b m)) ∧
    met C hr hq (put relayLink (finalRoom b m)) ∧
    served C hr hq tail (finalRoom b m) ∧
    charge w = keys ∧ calibration gTwo (charge w) = 3 ∧
    ¬ fits (times k (atSite z)) N := by
  intro hr hq tail z w
  have ok : accepts b tail := by
    intro a ha
    exact .inl (List.mem_replicate.mp ha).2
  obtain ⟨run,all,_⟩ := allStagesPaid C hc hr hq tail (lastMode b m) ok
  obtain ⟨first,_,_,yes,_,done,_⟩ := sameCycle C hc 0 m b
  have go : Executes stepQO w (loadAt flat relayLink true m) (put relayLink z) :=
    (executes_append stepQO (schedule 0 b) (plan tail) _ _).mpr
      ⟨put relayLink (finalRoom b m),first,run⟩
  have pay : charge w = keys := by
    unfold w
    rw [charge_append,scheduleCost]
    cases tail with
    | nil => exact Finset.union_empty _
    | cons a l => rw [totalPrice,Finset.union_idempotent]
  refine ⟨go,⟨⟨_,go⟩,?_⟩,yes,done,all,pay,?_,exceeds k hk b m N⟩
  · change calibration gTwo (charge w) ≤ _
    rw [pay]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [pay]
    exact ServingMotion.exact_bill site

theorem minimumRoomSplit (m : Memory) (N : ℤ) :
    (fits (times 2 (atSite (terminal false m))) N ↔ 144 ≤ N) ∧
    (fits (times 2 (atSite (terminal true m))) N ↔ 48 ≤ N) := by
  have e (b : Bool) : atSite (terminal b m) = atSite (finalRoom b m) := by
    unfold atSite
    rw [terminalField]
  rw [e,e]
  exact (exactSpace m N).2.2.2

end Seeker.Cost
