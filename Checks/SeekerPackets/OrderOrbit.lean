import OrderFrames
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

def twice (s : Room) := hand (hand s)
def four (s : Room) := twice (twice s)
def part (s : Room) (b : Bool) :=
  (segment (signal s) b).append (segment (signal (hand s)) true)
def midwayAt (s : Room) (b : Bool) := shiftGrid (twice s) (sixAt b s.1.2)
def restored (s : Room) := shiftGrid (four s) (earlier s.1.2)

theorem half (s : Room) (r : held (R s)) :
    L (twice s) = L s ∧ held (R (twice s)) ∧
    rightD (twice s) = J (J (rightD s)) ∧ Forced s ∧ Forced (hand s) := by
  obtain ⟨x,y,h⟩ := savedRings _ r
  obtain ⟨z,a,b⟩ := savedRings _ y
  exact ⟨z.trans x,a,b.trans (congrArg J h),nativeOrder s r,nativeOrder _ y⟩

theorem restoredAll (s : Room) (r : held (R s)) :
    (Forced s ∧ Forced (hand s) ∧ Forced (twice s) ∧ Forced (hand (twice s))) ∧
    L (four s) = L s ∧ R (four s) = R s ∧
    ∀ i : ServiceMemory.Inside, value ((four s).2.2 i) = value (s.2.2 i) := by
  obtain ⟨a,b,c,d,e⟩ := half _ r
  obtain ⟨f,g,h,i,j⟩ := half _ b
  have q (x : D) : J (J (J (J x))) = x := by
    obtain ⟨t,u⟩ := x
    cases t <;> cases u <;> rfl
  have u : rightD (four s) = rightD s := h.trans ((congrArg (fun x => J (J x)) c).trans (q _))
  have p : R (four s) = R s := (Seeker.Core.normal _ g).symm.trans
    ((congrArg Seeker.RingTest.state u).trans (Seeker.Core.normal _ r))
  exact ⟨⟨d,e,i,j⟩,f.trans a,p,Control.allInside (four s) s (f.trans a) p⟩

theorem runHalf (s : Room) (r : held (R s)) (b : Bool) (F G : JField)
    (e : fieldStep true (fieldStep b F) = G) :
    Executes step (part s b) (shiftGrid s F) (shiftGrid (twice s) G) := by
  subst G
  exact (executes_append step _ _ _ _).mpr
    ⟨_,oneBlock s r b F,oneBlock (hand s) (savedRings s r).2.1 true _⟩

theorem firstHalf (s : Room) (r : held (R s)) (b : Bool) :
    Executes step (part s b) s (midwayAt s b) := by
  have a : fieldStep true (fieldStep b s.1.2) = sixAt b s.1.2 := by cases b <;> rfl
  exact runHalf s r b _ _ a

theorem secondHalf (s : Room) (r : held (R s)) (b : Bool) :
    Executes step (part (twice s) (!b)) (midwayAt s b) (restored s) := by
  apply runHalf (twice s) (half _ r).2.1 (!b) (sixAt b s.1.2) (earlier s.1.2)
  cases b
  · rfl
  · change fly (lap (fly (fly s.1.2))) = _
    rw [FieldGate.commute,FieldGate.commute]
    rfl

theorem partCost (s : Room) (b : Bool) : charge (part s b) ⊆ keys := by
  rw [part,charge_append]; exact Finset.union_subset (segmentCost _ _) (segmentCost _ _)

end Seeker.Order
