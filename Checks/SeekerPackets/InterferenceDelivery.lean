import InterferenceWriter
import InterferenceTrial
import InterferenceFlux
import OrderGate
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
namespace Seeker.Interference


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

/-- The decomposition is linear bookkeeping. The unmodified field feeds the actual server. -/
theorem atWriter (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Room)
    (live : Live s) :
    ∃ j : TwoWays.Joint2, j ≠ zeroJ ∧ gainPair false j = j ∧
      s.1.2 = onlyAtJ site site j ∧
      (∀ b, gainPair false (lastPart b s.1.2 site site) = CornerScalar.joint (0,-8) j ∧
        gainPair false (lastPart b s.1.2 site site) ≠ zeroJ) ∧
      (gateAt s).1.2 = addField (lastPart false s.1.2) (lastPart true s.1.2) ∧
      gainPair false ((gateAt s).1.2 site site) = CornerScalar.joint (0,-16) j ∧
      WriterBoundary.ServesAt C hr (gateAt s) (CornerScalar.state k s) := by
  have serv := (cycleServes C hc hr s live).1
  obtain ⟨_,_,j,loc,form,nz⟩ := live
  refine ⟨j,nz,form,loc,fun b => ?_,actualSum _,?_,serv⟩
  · rw [loc,actualTerm,CornerScalar.project,form]
    refine ⟨rfl,?_⟩
    intro e
    apply nz
    simp [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,zeroJ] at e
    apply Prod.ext <;> apply Num4.ext <;> simp only [zeroJ] <;> omega
  · change gainPair false (arrival s.1.2 site site) = _
    rw [loc,transfer,CornerScalar.project,form]
    rfl

theorem joined (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (flip b : Bool) :
    let s := prior m
    let t := keeperState s
    let start := FirstPairRecord.start site flip m
    Executes step (full m b) start (out s) ∧ InClass C gTwo start ⟨gTwo,full m b⟩ ∧
    Executes step (part (twice s) (!b)) (midwayAt s b) (restored s) ∧
    Executes step Control.keeper (restored s) (merge t) ∧
    Executes step JointTicks.run (merge t) (meet s) ∧
    Executes step run (meet s) (out s) ∧
    Live t ∧ (∀ i, gainPair false (lastPart i t.1.2 site site) ≠ zeroJ) ∧
    lastPart false t.1.2 site site = lastPart true t.1.2 site site ∧
    (gateAt t).1.2 = addField (lastPart false t.1.2) (lastPart true t.1.2) ∧
    WriterBoundary.ServesAt C hr (gateAt t) (CornerScalar.state k t) ∧
    satisfies C hr (meet s) ∧ satisfies C hr (out s) ∧
    charge (full m b) = keys ∧ calibration gTwo (charge (full m b)) = 3 := by
  have live : Live (prior m) := (Control.service C hc hr _ (namedLive m)).2.2.2.1
  have r : held (R (prior m)) := (Control.drives _).2.1
  have a := (available _ live r C).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,both⟩ := Order.counterexample C hc hr m flip
  obtain ⟨go,ad,_,bill0⟩ := both b
  obtain ⟨_,joint,again,x,y,_⟩ := suffixRun C hc hr _ live r
  obtain ⟨j,_,_,loc,h,eq,_,server⟩ := atWriter C hc hr _ a
  have keep : Executes step Control.keeper (restored (prior m)) (merge (keeperState (prior m))) := by
    have back : restored (prior m) = merge (anchor (prior m)) :=
      backEq (prior m) (four (prior m)) (rawBook _)
    rw [back]
    exact (ServingMotion.executes_iff site (merge (anchor _)) _).mpr ⟨live.1,rfl⟩
  refine ⟨go,ad,secondHalf _ r b,keep,joint,again,a,fun i => (h i).2,?_,eq,server,x,y,bill0⟩
  rw [loc,actualTerm,actualTerm]

end Seeker.Interference
