import TwoSitesBits
import TwoSitesCause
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
namespace Seeker.FieldNetwork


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
set_option maxHeartbeats 6000000

def sameCell (p q : V3) (x y : Room) :=
  x.1.2 p q = y.1.2 p q ∧ x.1.1 = y.1.1 ∧ x.2 = y.2

theorem middleBlank (a : Bool) (m : Memory) :
    (advance (released a m)).1.2 site site = zeroJ := by
  change passage relayLink (released a m).1.2 site site = _
  obtain ⟨b,c,d,e,h⟩ := inFamily a m
  rw [h]
  exact (transportTable b c d e).1

/-- Even the whole complex joint in one fixed cell, plus all records and marks,
agrees at one of the first two cuts. -/
theorem oneCellBlind (C : NNReal) (hc : 1 ≤ C) (m : Memory) (p q : V3) :
    sameCell p q (released false m) (released true m) ∨
    sameCell p q (advance (released false m)) (advance (released true m)) := by
  have e := carriedForward C hc m
  by_cases h : p = site ∧ q = site
  · obtain ⟨rfl,rfl⟩ := h
    exact Or.inr ⟨(middleBlank false m).trans (middleBlank true m).symm,e.1,e.2⟩
  · refine Or.inl ⟨?_,e.1,e.2⟩
    rw [heldField,heldField]
    simp [onlyAtJ,h]

/-- Allow arbitrary code size and separate update functions for the two
blocks. A code determined locally at both cuts cannot predict the final guard. -/
theorem noSingleCell (C : NNReal) (hc : 1 ≤ C) (m : Memory) (p q : V3)
    {X : Type*} (code : Room → X)
    (reads : ∀ x y, sameCell p q x y → code x = code y)
    (f g : X → X) (d : X → Prop) :
    ¬ ∀ a, code (advance (released a m)) = f (code (released a m)) ∧
      (d (g (code (advance (released a m)))) ↔ ready (advance (advance (released a m)))) := by
  intro h
  have eq : code (advance (released false m)) = code (advance (released true m)) := by
    rcases oneCellBlind C hc m p q with startEq | midEq
    · exact (h false).1.trans ((congrArg f (reads _ _ startEq)).trans (h true).1.symm)
    · exact reads _ _ midEq
  have yes := (h false).2.mpr ((guardTrace false m).2.2.mpr rfl)
  have other := (congrArg (fun z => d (g z)) eq).mp yes
  exact Bool.noConfusion ((guardTrace true m).2.2.mp ((h true).2.mp other))

def ports (s : Room) := sample s.1.2

theorem flow (m : Memory) (a : Bool) :
    let s := released a m
    ports (advance s) = exchange (ports s) ∧
    ports (advance (advance s)) = exchange (ports (advance s)) :=
  admittedFamily (inFamily a m)

theorem firstCode (a : Bool) (m : Memory) :
    ports (released a m) = ((true,!a),vacant) := by
  unfold ports
  rw [heldField]
  cases a <;> rfl

theorem crossDependence (m : Memory) :
    let x := released false m
    let y := released true m
    (ports x).2 = (ports y).2 ∧
    (ports (advance x)).2 ≠ (ports (advance y)).2 ∧
    (ports (advance x)).1 = (ports (advance y)).1 ∧
    (ports (advance (advance x))).1 ≠ (ports (advance (advance y))).1 := by
  dsimp only
  rw [(flow m false).2,(flow m true).2,(flow m false).1,(flow m true).1,firstCode,firstCode]
  decide

theorem cannotDiscardField :
    sample spreadB = sample (onlyAtJ site corner (spreadB site corner)) ∧
    receive spreadB = zeroJ ∧
    receive (onlyAtJ site corner (spreadB site corner)) ≠ zeroJ := by
  refine ⟨?_,realCancellation.1,removingChanges.2.2⟩
  have home : spreadB site site = zeroJ := by rfl
  have ne : site ≠ corner := by decide
  unfold sample
  rw [home]
  simp [onlyAtJ,ne]

end Seeker.FieldNetwork
