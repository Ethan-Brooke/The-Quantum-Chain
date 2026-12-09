import CouplingPaths
import CouplingService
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
namespace Seeker.Coupling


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

/-- One odd edge at the writer, crossed on the last step by a returning heading. -/
def pin : LinksQ := fun k p => if k = 0 ∧ p = site then 1 else 0

theorem pinOdd : OddLoop pin := by
  have a : Path pin (MarkGrid.ahead 0 site) 1 := .forward 0 .origin
  have b : Path pin (MarkGrid.ahead 0 (MarkGrid.ahead 2 site)) 1 := .forward 2 a
  have c : Path pin (MarkGrid.ahead 2 site) 1 := .backward (t := 1) 0 b
  exact .inl (.backward (t := 1) 2 c)

theorem plateOdd (b : Bool) : OddLoop (plate b) := by
  let p : V3 := ⟨0,face b,0⟩
  have a : Path (plate b) p 0 := by
    cases b
    · exact .forward (p := site) (t := 0) 1 .origin
    · exact .backward (L := plate true) (p := ⟨0,-1,0⟩) (t := 0) 1 .origin
  have d : Path (plate b) (MarkGrid.ahead 2 p) 0 := .forward 2 a
  have e : Path (plate b) (MarkGrid.ahead 2 (MarkGrid.ahead 0 p)) 1 := by
    have r := Path.forward 0 d
    cases b <;> exact r
  have f : Path (plate b) (MarkGrid.ahead 0 p) 1 := by
    have z : plate b 2 (MarkGrid.ahead 0 p) = 0 := by simp [plate]
    simpa only [z,sub_zero] using (Path.backward (p := MarkGrid.ahead 0 p) (t := 1) 2 e)
  have g : Path (plate b) p 1 := by
    have z : plate b 0 p = 0 := by simp [plate,p]
    simpa only [z,sub_zero] using (Path.backward (p := p) (t := 1) 0 f)
  left
  cases b
  · exact .backward (t := 1) 1 g
  · exact .forward 1 g

set_option maxHeartbeats 5000000 in
theorem pinValue (a : Bool) :
    gainPair false (twiceQ pin (source a) site site) =
      (⟨0,0,-4,0⟩,⟨0,4,0,0⟩) := by
  cases a <;> rfl

theorem pinAcceptsBoth (C : NNReal) (hc : 1 ≤ C) (a : Bool) (m : Memory) :
    InClassQO C gTwo (put pin (start site a m)) ⟨gTwo,trial⟩ := by
  let y := cutQ pin (start site a m)
  have ok : runsQO (writer site) (put pin y) := by
    change gainPair false (twiceQ pin (source a) site site) ≠ zeroJ
    rw [pinValue]
    decide
  have paid : (act (writer site) y).1.1 (pairKey site) = true := by
    change Function.update y.1.1 (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  have go : Executes stepQO trial (put pin (start site a m))
      (put pin (ServingMotion.finish (act (writer site) y))) :=
    (executes_append stepQO motion (writeServe site) _ _).mpr
      ⟨_,motionRun _ _,_,⟨ok,rfl⟩,_,⟨paid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  refine ⟨⟨_,go⟩,?_⟩
  change calibration gTwo (charge trial) ≤ _
  rw [cost.2.1]
  exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.Coupling
