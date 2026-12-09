import T38Probe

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
namespace Seeker.Tube038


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm

def seat (U : LinksQ) (s : Room) : StQ gTwo := ((s.1,U,T),s.2)

def serveT (C : NNReal) (hr : Respects C) (hq : RespectsQ C) (U : LinksQ) (s : Room) :=
  Executes stepQO Coupling.trial (seat U s) (seat U (finishAt T s)) ∧
  WriterBoundary.ServesAt C hr (cutQ T s) (act (writer site) (cutQ T s)) ∧
  met C hr hq (seat U (finishAt T s))

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (U : LinksQ) (s : Room) (ok : proj T s ≠ zeroJ) : serveT C hr hq U s := by
  have fly : Executes stepQO Coupling.motion (seat U s) (seat U (cutQ T s)) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
     _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have kept := (finishData T s).2
  have srv := (FullLinkedService.service_iff C hc hr (cutQ T s)).mpr ok
  refine ⟨?_,srv,resultTransfer C hr hq _ srv.2.2.2.2.2.1⟩
  exact (executes_append stepQO Coupling.motion (writeServe site) _ _).mpr
    ⟨_,fly,_,⟨ok,rfl⟩,_,⟨kept,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

def stage (m : Memory) (b : Bool) : ℕ → Room
  | 0 => start site b m
  | n+1 => finishAt T (stage m b n)

def times : ℕ → Word Fr gTwo gTwo
  | 0 => .nil _
  | n+1 => (times n).append Coupling.trial

theorem live (m : Memory) (b : Bool) (n : ℕ) :
    proj T (stage m b n) ≠ zeroJ ∧ ready (stage m b (n+1)) := by
  induction n with
  | zero => exact firstReady m b
  | succ n ih => exact stays _ ih.2

theorem billT (n : ℕ) : charge (times (n+1)) = keys := by
  induction n with
  | zero => exact Coupling.cost.2.1
  | succ n ih =>
    rw [times,charge_append,ih,Coupling.cost.2.1,Finset.union_idempotent]

theorem every (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (U : LinksQ) (m : Memory) (b : Bool) (n : ℕ) :
    Executes stepQO (times n) (loadAt U T b m) (seat U (stage m b n)) ∧
    serveT C hr hq U (stage m b n) := by
  refine ⟨?_,original C hc hr hq U _ (live m b n).1⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (executes_append stepQO (times n) Coupling.trial _ _).mpr
      ⟨_,ih,(original C hc hr hq U _ (live m b n).1).1⟩

theorem allRepeats (C : NNReal) (hc : 1 ≤ C) (U : LinksQ) (m : Memory) (n : ℕ) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    charge (times (n+1)) = keys ∧ calibration gTwo (charge (times (n+1))) = 3 ∧
    (∀ b, serveT C hr hq U (stage m b n) ∧
      InClassQO C gTwo (loadAt U T b m) ⟨gTwo,times (n+1)⟩) ∧
    memoryEq (seat U (stage m false (n+1))) (seat U (stage m true (n+1))) := by
  intro hr hq
  have g (b : Bool) := (every C hc hr hq U m b (n+1)).1
  refine ⟨(exactTask C hr).1,(fixedFamily C hc hr hq m).2.1,billT n,?_,?_,
    memoryRun _ (x := loadAt U T false m) (y := loadAt U T true m) ⟨rfl,rfl⟩ (g false) (g true)⟩
  · rw [billT]; exact ServingMotion.exact_bill site
  · intro b
    refine ⟨(every C hc hr hq U m b n).2,⟨_,g b⟩,?_⟩
    change calibration gTwo (charge (times (n+1))) ≤ _
    rw [billT]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.Tube038
