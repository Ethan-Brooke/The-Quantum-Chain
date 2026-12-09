import ControlBack
import ControlLoop
import ControlGrid
import ReturnSeries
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
namespace Seeker.Control


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

def middle (s : St gTwo) := Back.done (result s)
def exchanged (s : St gTwo) := done (middle s)
def network := forward.append (Back.one.append one)

theorem driveLaw (x y : D) (i j : Bool) (hx : pole x = j)
    (hy : y = if i then J x else x) : pole y = (i ^^ j) := by
  rw [hy,← hx]
  cases i
  · simp
  · simp only [if_true,rotated]
    cases pole x <;> rfl

theorem feedback (s : St gTwo) :
    leftD (middle s) = (if (L s).1 ^^ (R s).1 then J (leftD (result s)) else leftD (result s)) ∧
    (L (middle s)).1 = (R s).1 ∧ (R (middle s)).1 = ((L s).1 ^^ (R s).1) ∧
    held (L (exchanged s)) ∧ held (R (exchanged s)) ∧
    (L (exchanged s)).1 = (R s).1 ∧ (R (exchanged s)).1 = (L s).1 := by
  obtain ⟨l,r,a,b⟩ := drives s
  obtain ⟨fixed,h,t⟩ := Back.heldStep (result s) l
  have m : (L (middle s)).1 = (R s).1 := by
    have eq := driveLaw _ _ _ _ (Contact.sideBit _ l) t
    change pole (readD (L (Back.done (result s)))) = _ at eq
    rw [Contact.sideBit _ h,b,a] at eq
    unfold middle
    rw [eq]
    cases (L s).1 <;> cases (R s).1 <;> rfl
  have n : (R (middle s)).1 = ((L s).1 ^^ (R s).1) := (congrArg Prod.fst fixed).trans b
  have rm : held (R (middle s)) := by unfold middle; rw [fixed]; exact r
  obtain ⟨last,hz,u⟩ := heldStep (middle s) rm
  refine ⟨?_,m,n,?_,hz,(congrArg Prod.fst last).trans m,?_⟩
  · rw [b] at t; exact t
  · unfold exchanged; rw [last]; exact h
  · have eq := driveLaw _ _ _ _ (Contact.sideBit _ rm) u
    change pole (readD (R (done (middle s)))) = _ at eq
    rw [Contact.sideBit _ hz,m,n] at eq
    unfold exchanged
    rw [eq]
    cases (L s).1 <;> cases (R s).1 <;> rfl

theorem price : charge network = resource gTwo (pKeepTwo site).val := by
  rw [network,charge_append,charge_append,billing.2,Back.cost,billing.1,Finset.union_self,
    Finset.union_self]

theorem threeServices (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : St gTwo)
    (live : Live s) :
    Executes step network s (exchanged s) ∧ InClass C gTwo s ⟨gTwo,network⟩ ∧
    Executes step run (ready (settled s)) (result s) ∧
    Executes step run (Back.ready (result s)) (middle s) ∧
    Executes step run (ready (middle s)) (exchanged s) ∧
    satisfies C hr (result s) ∧ satisfies C hr (middle s) ∧ satisfies C hr (exchanged s) ∧
    Live (exchanged s) ∧ (exchanged s).1.1 = s.1.1 ∧
    calibration gTwo (charge network) = 3 := by
  obtain ⟨a,_,aa,ha,ta,ga,_⟩ := service C hc hr s live
  obtain ⟨b,bb,hb,tb,gb,_⟩ := Back.oneService C hc hr (result s) (result s) ha rfl
  obtain ⟨c,cc,hh,tc,gc,_⟩ := oneService C hc hr (middle s) (middle s) hb rfl
  have ok : Executes step network s (exchanged s) :=
    (executes_append step _ _ _ _).mpr
      ⟨_,a,(executes_append step _ _ _ _).mpr ⟨_,b,c⟩⟩
  refine ⟨ok,⟨⟨_,ok⟩,?_⟩,aa,bb,cc,ta,tb,tc,hh,?_,?_⟩
  · change calibration gTwo (charge network) ≤ _
    rw [price]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · exact ((congrArg Prod.fst gc).trans (unchangedBook _)).trans
      (((congrArg Prod.fst gb).trans (unchangedBook _)).trans
        ((congrArg Prod.fst ga).trans (unchangedBook _)))
  · rw [price]; exact ServingMotion.exact_bill site

theorem swappedTests (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : St gTwo)
    (live : Live s) :
    (answers C (exchanged s) leftWire ↔ (R s).1 = true) ∧
    (answers C (exchanged s) rightWire ↔ (L s).1 = true) := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := threeServices C hc hr s live
  obtain ⟨_,_,_,l,r,a,b⟩ := feedback s
  obtain ⟨u,v,_⟩ := paidTests C hc _ h.1
  have x : pole (leftD (exchanged s)) = (R s).1 := (Contact.sideBit _ l).trans a
  have y : pole (rightD (exchanged s)) = (L s).1 := (Contact.sideBit _ r).trans b
  rw [u,v,x,y]
  exact ⟨Iff.rfl,Iff.rfl⟩


def history := (writeServe site).append network

theorem exchangeFromProduct (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (flip : Bool) :
    let s := named m
    let z := exchanged s
    Executes step history (FirstPairRecord.start site flip m) z ∧
    InClass C gTwo (FirstPairRecord.start site flip m) ⟨gTwo,history⟩ ∧
    satisfies C hr s ∧ satisfies C hr (result s) ∧ satisfies C hr (middle s) ∧
    satisfies C hr z ∧ z.1.1 = s.1.1 ∧
    (answers C z leftWire ↔ value (m.2 9) = true) ∧
    (answers C z rightWire ↔ value (m.2 0) = true) ∧
    charge history = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (charge history) = 3 := by
  obtain ⟨head,task,cost⟩ := initialService C hc hr m flip
  obtain ⟨tail,_,_,_,_,ta,tb,tc,_,book,_⟩ := threeServices C hc hr _ (namedLive m)
  have ok : Executes step history (FirstPairRecord.start site flip m) (exchanged (named m)) :=
    (executes_append step _ _ _ _).mpr ⟨_,head,tail⟩
  have e : charge history = resource gTwo (pKeepTwo site).val := by
    rw [history,charge_append,cost,bill,price,Finset.union_self]
  obtain ⟨l,r⟩ := swappedTests C hc hr _ (namedLive m)
  refine ⟨ok,⟨⟨_,ok⟩,?_⟩,task,ta,tb,tc,book,l,r,e,?_⟩
  · change calibration gTwo (charge history) ≤ _
    rw [e]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [e]; exact ServingMotion.exact_bill site

end Seeker.Control

