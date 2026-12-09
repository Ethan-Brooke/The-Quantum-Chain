import InterferenceSupport
import InterferenceSplit
import InterferenceMass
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

def patternAt (F : JField) : Prop :=
  (∀ b, gainPair false (returned b F site site) ≠ zeroJ ∧
    gainPair false (returned b F site flank) ≠ zeroJ) ∧
  returned false F site site = returned true F site site ∧
  sixAt true F site flank = zeroJ ∧
  (∀ T : JField → JField, (∀ G p q, G p q = zeroJ → T G p q = zeroJ) →
    emptyRow (fly (T (lap F))))

theorem splitLive (s : Room) (live : Live s) : patternAt s.1.2 := by
  obtain ⟨_,_,j,loc,form,nz⟩ := live
  rw [loc]
  refine ⟨fun b => ⟨?_,?_⟩,(homeTerms false j).trans (homeTerms true j).symm,
    destructive j,absent j⟩
  · rw [homeTerms,CornerScalar.project,form]
    intro e
    apply nz
    simp [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,zeroJ] at e
    apply Prod.ext <;> apply Num4.ext <;> simp [zeroJ] <;> omega
  · rw [sideTerms]
    intro e
    apply nz
    cases b <;> simp only [gainPair,sideMap,signed,zeroJ,Prod.ext_iff,Num4.ext_iff,Bool.false_eq_true,if_true,if_false,neg_one_mul,one_mul] at e form <;>
      apply Prod.ext <;> apply Num4.ext <;> simp [zeroJ] <;> omega

theorem fullWitness (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (flip : Bool) :
    let s := prior m
    let start := FirstPairRecord.start site flip m
    patternAt s.1.2 ∧ Forced s ∧ satisfies C hr (named m) ∧ satisfies C hr s ∧
    satisfies C hr (meet s) ∧ satisfies C hr (out s) ∧ Executes step run (meet s) (out s) ∧
    (out s).1.1 = (named m).1.1 ∧ cls C (out s) = cls C s ∧
    ∀ b, Executes step (part s b) s (midwayAt s b) ∧
      RawSelector.mass (midwayAt s b).1.2 = 64 * RawSelector.mass s.1.2 ∧
      Executes step (full m b) start (out s) ∧
      InClass C gTwo start ⟨gTwo,full m b⟩ ∧
      (FieldGate.probe C (midwayAt s b) ↔ b = true) ∧
      charge (full m b) = keys ∧ calibration gTwo (charge (full m b)) = 3 := by
  obtain ⟨_,q,_,u,v,w,x,y,z,c,t⟩ := Order.counterexample C hc hr m flip
  have live : Live (prior m) := (Control.service C hc hr _ (namedLive m)).2.2.2.1
  have r : held (R (prior m)) := (Control.drives _).2.1
  exact ⟨splitLive _ live,q.1,u,v,w,x,y,z,c,fun b => ⟨firstHalf _ r b,atCut _ live b,t b⟩⟩

end Seeker.Interference
