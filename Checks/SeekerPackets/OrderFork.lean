import OrderReturn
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
namespace Seeker.Order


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

def full (m : Memory) (b : Bool) := Control.path.append (historyWord (prior m) b)
def common (s : Room) := beginRead (signal s)

theorem sameReadThenTick (s : Room) (b : Bool) :
    ∃ rest : Word Fr (nextCtx gTwo b) gTwo,
      historyWord s b = (common s).append (.cons (tick gTwo b) rest) := by
  obtain ⟨t,e⟩ := literalFirst b
  let x := (segment (signal (hand s)) true).append ((part (twice s) (!b)).append tail)
  refine ⟨t.append x,?_⟩
  change (((common s).append (weave b)).append (segment (signal (hand s)) true)).append
    ((part (twice s) (!b)).append tail) = _
  rw [Word.append_assoc,Word.append_assoc,e]
  rfl

theorem bothTicks (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : Room) (live : Live s) (r : held (R s)) (b : Bool) :
    Executes step (common s) s (staged s) ∧
    (∃ rest : Word Fr (nextCtx gTwo b) gTwo,
      historyWord s b = (common s).append (.cons (tick gTwo b) rest) ∧
      Executes step rest (act (tick gTwo b) (staged s)) (out s)) ∧
    Executes step (historyWord s b) s (out s) ∧
    (probe C (midwayAt s b) ↔ b = true) := by
  have first := ((firstContact s r).2.1 _).mpr rfl
  have all : Executes step (historyWord s b) s (out s) :=
    (executes_append step _ _ _ _).mpr ⟨_,firstHalf s r b,
      (executes_append step _ _ _ _).mpr ⟨_,secondHalf s r b,(suffixRun C hc hr s live r).1⟩⟩
  refine ⟨first,?_,all,(probeIff C hc _).trans (writerAtSix b s live)⟩
  obtain ⟨w,e⟩ := sameReadThenTick s b
  refine ⟨w,e,?_⟩
  rw [e] at all
  obtain ⟨t,go,rest⟩ := (executes_append step _ _ _ _).mp all
  have eq := endpoint _ go first
  subst t
  obtain ⟨_,⟨_,rfl⟩,h⟩ := rest
  exact h

theorem counterexample (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (flip : Bool) :
    let s := prior m
    let start := FirstPairRecord.start site flip m
    signal s = (value (m.2 0) ^^ value (m.2 9)) ∧
    (Forced s ∧ Forced (hand s) ∧ Forced (twice s) ∧ Forced (hand (twice s))) ∧
    (∀ q, Executes step (beginRead q) s (staged s) ↔ q = signal s) ∧
    satisfies C hr (named m) ∧ satisfies C hr s ∧ satisfies C hr (meet s) ∧
    satisfies C hr (out s) ∧ Executes step run (meet s) (out s) ∧
    (out s).1.1 = (named m).1.1 ∧ cls C (out s) = cls C s ∧
    ∀ b, Executes step (full m b) start (out s) ∧
      InClass C gTwo start ⟨gTwo,full m b⟩ ∧
      (probe C (midwayAt s b) ↔ b = true) ∧
      charge (full m b) = keys ∧ calibration gTwo (charge (full m b)) = 3 := by
  have live : Live (prior m) := (Control.service C hc hr _ (namedLive m)).2.2.2.1
  have r : held (R (prior m)) := (Control.drives _).2.1
  obtain ⟨head,_,a,b,book,_,price,_⟩ := Control.fromProduct C hc hr m flip
  obtain ⟨_,_,orig,d,e,cl,paid,_⟩ := suffixRun C hc hr _ live r
  refine ⟨(Control.drives (named m)).2.2.2,(restoredAll _ r).1,(firstContact _ r).2.1,
    a,b,d,e,orig,paid.trans book,cl,?_⟩
  intro i
  obtain ⟨_,_,flight,test⟩ := bothTicks C hc hr _ live r i
  have exec : Executes step (full m i) (FirstPairRecord.start site flip m) (out (prior m)) :=
    (executes_append step _ _ _ _).mpr ⟨_,head,flight⟩
  have eq : charge (full m i) = keys := by
    change charge Control.path = keys at price
    rw [full,charge_append,price,sameKeys,Finset.union_self]
  refine ⟨exec,⟨⟨_,exec⟩,?_⟩,test,eq,?_⟩
  · change calibration gTwo (charge (full m i)) ≤ _
    rw [eq]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [eq]; exact ServingMotion.exact_bill site

end Seeker.Order
