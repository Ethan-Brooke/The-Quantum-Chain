import PairPhase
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

abbrev Snapshot := (TiedGrid.Rc → Bool) × Memory
abbrev Block := Word Fr gTwo gTwo
abbrev Pick := List Snapshot → Block
def see (x : StQ gTwo) : Snapshot := (x.1.1.1,x.2)

/-- A trace predicate on existing executions, with an arbitrary choice from
    the entire observed history at each return. No action is added to Fr. -/
def follows (k : Pick) : List Snapshot → StQ gTwo → List Block → StQ gTwo → Prop
  | _,x,[],z => z = x
  | past,x,w :: ws,z => w = k (see x :: past) ∧
      ∃ u, Executes stepQO w x u ∧ follows k (see x :: past) u ws z

def chain : List Block → Block
  | [] => .nil _
  | w :: ws => w.append (chain ws)

theorem underlying (k : Pick) (ws : List Block) {past : List Snapshot} {x z : StQ gTwo}
    (r : follows k past x ws z) : Executes stepQO (chain ws) x z := by
  induction ws generalizing past x with
  | nil => change z = x at r; subst z; rfl
  | cons w ws ih =>
    obtain ⟨_,u,a,b⟩ := r
    exact (executes_append stepQO w (chain ws) _ _).mpr ⟨u,a,ih b⟩

theorem matchTrace (k : Pick) (ws : List Block) {past : List Snapshot} {x y z : StQ gTwo}
    (same : ∀ c, InClassQO c gTwo x = InClassQO c gTwo y)
    (eq : memoryEq x y) (r : follows k past x ws z) :
    ∃ t, follows k past y ws t ∧ memoryEq z t ∧
      (∀ c, InClassQO c gTwo z = InClassQO c gTwo t) ∧ t.1.2 = y.1.2 := by
  induction ws generalizing past x y with
  | nil =>
    change z = x at r
    subst z
    exact ⟨y,rfl,eq,same,rfl⟩
  | cons w ws ih =>
    obtain ⟨e,u,a,b⟩ := r
    obtain ⟨v,d⟩ := Downstream.replay w same a
    have next := memoryRun w eq a d
    obtain ⟨t,f,g,h,l⟩ := ih (afterCommon w same a d) next b
    have obs : see x = see y := Prod.ext eq.1 eq.2
    rw [obs] at e f
    exact ⟨t,⟨e,v,d,f⟩,g,h,l.trans (fixedQuarterLinks w d)⟩

theorem adaptiveNeedsOdd (k : Pick) (ws : List Block) (past : List Snapshot)
    (U V : LinksQ) (m : Memory) (C : NNReal)
    (left : ∃ z, follows k past (loadAt U V false m) ws z ∧
      InClassQO C gTwo (loadAt U V false m) ⟨gTwo,chain ws⟩)
    (right : ¬ ∃ z, follows k past (loadAt U V true m) ws z ∧
      InClassQO C gTwo (loadAt U V true m) ⟨gTwo,chain ws⟩) :
    OddLoop U ∨ OddLoop V := by
  by_contra n
  have same := fun c => allProfiles c U V m (fun e => n (.inl e)) (fun e => n (.inr e))
  obtain ⟨z,run,paid⟩ := left
  obtain ⟨t,r,_,_,_⟩ := matchTrace k ws same ⟨rfl,rfl⟩ run
  rw [same C] at paid
  exact right ⟨t,r,paid⟩

end Seeker.CoreTest
