import FlightService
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
namespace Seeker.CommonFlight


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

set_option maxHeartbeats 35000000
set_option maxRecDepth 64000

theorem offFibre (b : Bool) (p q : V3) (h : p ≠ site) : spread b p q = zeroJ := by
  have localZero (k : Fin 3) (L : V3 → ZMod 4) (F : JField)
      (z : ∀ r, F p r = zeroJ) (r : V3) : tickSecondThrough k L F p r = zeroJ := by
    have e : relay ⟨0,0,0,0⟩ = ⟨0,0,0,0⟩ := rfl
    simp only [tickSecondThrough,tickThrough,z,zeroJ,e,APFSib.Links.iPow_zero_num]
    rfl
  have u : ∀ r, unitField p r = zeroJ := by intro r; simp [unitField,onlyAtJ,h]
  unfold spread twiceQ passage
  repeat' apply localZero
  exact u

theorem edgeOnly (q : V3) (n : q ≠ site) (e : q ≠ edge) (F : JField) :
    tickSecondThrough 0 (background false 0) F site q =
    tickSecondThrough 0 (relayLink 0) F site q := by
  have d : MarkGrid.behind 0 q ≠ edge := by
    intro a
    apply n
    rcases q with ⟨x,y,z⟩
    simp [MarkGrid.behind,edge,site,V3.mk.injEq] at a ⊢
    omega
  simp only [tickSecondThrough,tickThrough,background,Bool.false_eq_true,↓reduceIte,d,e,
    and_false]

def beforeX (F : JField) :=
  tickSecondThrough 2 (relayLink 2) (tickSecondThrough 1 (relayLink 1) F)
theorem firstThree :
    passage (background false) unitField site = passage relayLink unitField site := by
  funext q
  by_cases n : q = site
  · subst q; rfl
  by_cases e : q = edge
  · subst q; rfl
  exact edgeOnly q n e (beforeX unitField)

theorem justCenter (p q : V3) (h : ¬ (p = site ∧ q = site)) :
    spread false p q = spread true p q := by
  by_cases a : p = site
  · subst p
    have n : q ≠ site := fun c => h ⟨rfl,c⟩
    by_cases e : q = edge
    · subst q; rfl
    change tickSecondThrough 0 (background false 0)
        (beforeX (passage (background false) unitField)) site q =
      tickSecondThrough 0 (relayLink 0) (beforeX (passage relayLink unitField)) site q
    rw [edgeOnly q n e]
    simp only [beforeX,tickSecondThrough,firstThree]
  · rw [offFibre _ _ _ a,offFibre _ _ _ a]

theorem localBoth (b : Bool) :
    let L := background b
    cycle3 L (cycle3 L unitField) = spread b ∧
    cycle3 L (cycle3 L (spread b)) = twiceQ L (spread b) := by
  intro L
  have lap (F : JField) (a : layer 0 F) :
      cycle3 L (cycle3 L F) = twiceQ L F ∧ layer 0 (twiceQ L F) := by
    obtain ⟨e,u⟩ := autonomous L a
    obtain ⟨g,c⟩ := autonomous L u
    rw [e,g]
    exact ⟨rfl,c⟩
  obtain ⟨e,l⟩ := lap _ oneOrigin.2
  exact ⟨e,(lap _ l).1⟩

theorem onlyOneChange (m : Memory) (p q : V3) (h : ¬ (p = site ∧ q = site)) :
    (arrive (-1,-1) false m).1.2 p q = (arrive (-1,-1) true m).1.2 p q := by
  rw [scaledCut,scaledCut]
  exact congrArg (joint (-1,-1)) (justCenter p q h)

end Seeker.CommonFlight
