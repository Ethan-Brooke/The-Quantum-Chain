import ReuseMarks
import ReusePhase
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
namespace Seeker.Reuse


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

open APFOne.RelativeRead (knockWord)
def schedule (n : ℕ) (b : Bool) := motion.append (knockWord n (remaining b))
def resultState (b : Bool) (m : Memory) := put relayLink (finalRoom b m)
noncomputable def settledStart : Memory := (RelativeRecombination.ready (occTwo site)).2

theorem settledTurns :
    (∀ n, firstOf (rotated n settledStart) = firstOf settledStart) ∧
    readsCell (secondOf (rotated 4 settledStart)) = readsCell (secondOf settledStart) ∧
    (∀ n, 0 < n → n < 4 →
      readsCell (secondOf (rotated n settledStart)) ≠ readsCell (secondOf settledStart)) :=
  genuineCycle settledStart (RelativeRecombination.ready_supply (occTwo site)).2

theorem scheduleCost (n : ℕ) (b : Bool) : charge (schedule n b) = keys := by
  rw [schedule,charge_append,Coupling.cost.1,Finset.empty_union]
  exact circleKeys n _ (remainderCost b)

theorem sameCycle (C : NNReal) (hc : 1 ≤ C) (n : ℕ) (m : Memory) (b : Bool) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    let t := rotated n m
    let y := put relayLink (firstEnd b t)
    let z := resultState b t
    Executes stepQO (schedule n b) (loadAt flat relayLink true m) z ∧
    InClassQO C gTwo (loadAt flat relayLink true m) ⟨gTwo,schedule n b⟩ ∧
    Executes stepQO (firstTail b) (put relayLink (freshCut true t)) y ∧ met C hr hq y ∧
    Executes stepQO (leg (!b)) y z ∧ met C hr hq z ∧
    charge (schedule n b) = keys ∧ calibration gTwo (charge (schedule n b)) = 3 := by
  obtain ⟨first,f,second,g,tail⟩ := twoServices C hc b (rotated n m)
  have go : Executes stepQO (schedule n b) (loadAt flat relayLink true m)
      (resultState b (rotated n m)) :=
    (executes_append stepQO motion _ _ _).mpr ⟨_,motionRun relayLink (start site true m),
      (circleAtReturn true n m (remaining b) _).mpr tail⟩
  refine ⟨go,⟨⟨_,go⟩,?_⟩,first,f,second,g,scheduleCost n b,?_⟩
  · change calibration gTwo (charge (schedule n b)) ≤ _
    rw [scheduleCost]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [scheduleCost]
    exact ServingMotion.exact_bill site

theorem split (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    memoryEq (resultState false m) (resultState true m) ∧
    ¬ InClassQO C gTwo (resultState false m) sameWord.val ∧
    InClassQO C gTwo (resultState true m) sameWord.val ∧
    APFB01.physicalClass (InClassQO C gTwo) (resultState false m) ≠
      APFB01.physicalClass (InClassQO C gTwo) (resultState true m) := by
  have no : ¬ InClassQO C gTwo (resultState false m) sameWord.val :=
    fun go => (by simp [permit] : ¬ permit false false) ((gates C hc (lastMode false m) false).1.mp go)
  have yes : InClassQO C gTwo (resultState true m) sameWord.val :=
    (gates C hc (lastMode true m) false).1.mpr (.inr rfl)
  refine ⟨sameMemory C hc m,no,yes,?_⟩
  let test : APFB01.PhysicalState (InClassQO C gTwo) → Prop := Quot.lift
    (fun x => InClassQO C gTwo x sameWord.val) (fun _ _ e => congrFun e _)
  intro eq
  exact no ((congrArg test eq).mpr yes)

theorem furtherUse (C : NNReal) (hc : 1 ≤ C) (n : ℕ) (m : Memory) (b k : Bool) (ks : List Bool) :
    let w := (schedule n b).append (plan (k :: ks))
    charge w = keys ∧ calibration gTwo (charge w) = 3 ∧
    (InClassQO C gTwo (loadAt flat relayLink true m) ⟨gTwo,w⟩ ↔
      b = true ∨ false ∉ k :: ks) := by
  intro w
  let t := rotated n m
  have pay : charge w = keys := by
    unfold w
    rw [charge_append,scheduleCost,totalPrice,Finset.union_idempotent]
  have go := (sameCycle C hc n m b).1
  have iff := exactLanguage C hc (lastMode b t) k ks
  refine ⟨pay,by rw [pay]; exact ServingMotion.exact_bill site,?_⟩
  rw [← iff]
  constructor
  · rintro ⟨⟨z,run⟩,_⟩
    obtain ⟨y,first,last⟩ := (executes_append stepQO (schedule n b) (plan (k :: ks)) _ _).mp run
    have eq := uniqueQ _ first go
    subst y
    refine ⟨⟨_,last⟩,?_⟩
    change calibration gTwo (charge (plan (k :: ks))) ≤ _
    rw [totalPrice]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rintro ⟨⟨z,last⟩,_⟩
    refine ⟨⟨z,(executes_append stepQO (schedule n b) (plan (k :: ks)) _ _).mpr
      ⟨_,go,last⟩⟩,?_⟩
    change calibration gTwo (charge w) ≤ _
    rw [pay]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.Reuse
