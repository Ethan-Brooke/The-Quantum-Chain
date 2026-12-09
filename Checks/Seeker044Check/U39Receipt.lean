import U39World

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
namespace Seeker.Fixed039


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038

/-- The whole history, on W-04. The supplied comparison product is
    evaluated under the very same service, not added to the required family. -/
theorem bothSigns (C : NNReal) (hc : 1 ≤ C) (m : Memory) (n : ℕ) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    charge (times (n+1)) = keys ∧ calibration gTwo (charge (times (n+1))) = 3 ∧
    (∀ b, serveT C hr hq T (stage m b n) ∧
      InClassQO C gTwo (loadAt T T b m) ⟨gTwo,times (n+1)⟩) ∧
    serveT C hr hq T (negStage m n) ∧
    InClassQO C gTwo (seat T (control39 m)) ⟨gTwo,times (n+1)⟩ ∧
    memoryEq (seat T (stage m true (n+1))) (seat T (negStage m (n+1))) ∧
    measured (cell39 (stage m true (n+1))) = measured (cell39 (negStage m (n+1))) ∧
    cross39 (cell39 (negStage m (n+1))) = -cross39 (cell39 (stage m true (n+1))) := by
  intro hr hq
  obtain ⟨jo,fam,price,numKeys,orig,_⟩ := allRepeats C hc T m n
  have pos := (every C hc hr hq T m true (n+1)).1
  have neg := (negativeRun C hc hr hq m (n+1)).1
  refine ⟨jo,fam,price,numKeys,orig,(negativeRun C hc hr hq m n).2,
    ⟨⟨_,neg⟩,(orig true).2.2⟩,memoryRun _ (x := loadAt T T true m) (y := seat T (control39 m)) ⟨rfl,rfl⟩ pos neg,equalPower m n⟩

def view39 (s : Room) := (s.1.1,s.2,measured (cell39 s))

theorem noReader39 (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    view39 (stage m true 2) = view39 (negStage m 2) ∧
    ¬ ∃ readSign : _ → Bool, readSign (view39 (stage m true 2)) = true ∧
      readSign (view39 (negStage m 2)) = false := by
  obtain ⟨_,_,_,_,_,_,_,⟨books,marks⟩,weights,_⟩ := bothSigns C hc m 1
  have e : view39 (stage m true 2) = view39 (negStage m 2) :=
    Prod.ext books (Prod.ext marks weights)
  refine ⟨e,?_⟩
  rintro ⟨f,a,b⟩
  rw [e,b] at a
  contradiction

theorem persists39 (m : Memory) (n : ℕ) :
    cross39 (returned m true n) ≠ (0,0) ∧ cross39 (returned m true (n+1)) ≠ (0,0) := by
  induction n with
  | zero =>
    rw [first39,second39]
    decide
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [relative39]
    have a := ih.1
    intro e
    have t : 128*(cross39 (returned m true n)).2 = 0 ∧ -128*(cross39 (returned m true n)).1 = 0 := Prod.mk.inj e
    apply a
    apply Prod.ext
    · change (cross39 (returned m true n)).1 = 0
      omega
    · change (cross39 (returned m true n)).2 = 0
      omega

theorem hidden39 (C : NNReal) (hc : 1 ≤ C) (m : Memory) (n : ℕ) :
    view39 (stage m true (n+1)) = view39 (negStage m (n+1)) ∧
    cross39 (cell39 (stage m true (n+1))) ≠ cross39 (cell39 (negStage m (n+1))) := by
  obtain ⟨_,_,_,_,_,_,_,⟨books,marks⟩,weights,opp⟩ := bothSigns C hc m n
  refine ⟨Prod.ext books (Prod.ext marks weights),?_⟩
  rw [opp,seen39]
  intro eq
  have f := congrArg Prod.fst eq
  have g := congrArg Prod.snd eq
  change (cross39 (returned m true n)).1 = -(cross39 (returned m true n)).1 at f
  change (cross39 (returned m true n)).2 = -(cross39 (returned m true n)).2 at g
  apply (persists39 m n).1
  apply Prod.ext
  · change (cross39 (returned m true n)).1 = 0
    omega
  · change (cross39 (returned m true n)).2 = 0
    omega

end Seeker.Fixed039
