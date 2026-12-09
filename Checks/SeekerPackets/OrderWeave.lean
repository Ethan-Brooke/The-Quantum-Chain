import OrderStage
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

def weave : Bool → Word Fr gTwo gTwo
  | false => .cons (.grid _ (.tick1 (0,0))) (.cons (advance (1,0))
    (.cons (.grid _ (.tick1 (1,0))) (.cons (advance (2,0))
    (.cons (.grid _ (.tick1 (2,0))) (.cons (advance (0,0)) (.nil _))))))
  | true => .cons (.grid _ (.tick2 (0,0))) (.cons (advance (0,1))
    (.cons (.grid _ (.tick2 (0,1))) (.cons (advance (0,2))
    (.cons (.grid _ (.tick2 (0,2))) (.cons (advance (0,0)) (.nil _))))))

def beginRead (q : Bool) : Word Fr gTwo gTwo :=
  .cons crossDrive (.cons (advance (0,0)) (.cons showChange (.single (sense q))))
def segment (q b : Bool) := (beginRead q).append (weave b)
def hand (s : Room) := shiftGrid (finishKnock s) s.1.2

theorem readRun (q : Bool) (s : Room) :
    Executes step (beginRead q) s (staged s) ↔ runs (sense q) (staged s) := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨ok,_⟩,_⟩
    exact ok
  · intro ok
    cases q <;> exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨ok,rfl⟩,rfl⟩

theorem timed (s : Room) (b : Bool) (F : JField) :
    Executes step (weave b) (shiftGrid (staged s) F) (shiftGrid (hand s) (fieldStep b F)) := by
  cases b <;> exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem literalFirst (b : Bool) :
    ∃ rest : Word Fr (nextCtx gTwo b) gTwo, weave b = Word.cons (tick gTwo b) rest := by
  cases b <;> exact ⟨_,rfl⟩

theorem driveNext (s : Room) : signal (hand s) = (!signal s) :=
  congrArg Prod.fst (completed s).2

theorem savedRings (s : Room) (h : held (R s)) :
    L (hand s) = L s ∧ held (R (hand s)) ∧ rightD (hand s) = J (rightD s) := by
  have e : R (hand s) = Seeker.RingTest.state (J (rightD s)) := by
    have a := congrArg APFPaper5.K1.SideAndRing.knock (Seeker.Core.normal _ h).symm
    exact (completed s).2.trans (a.trans (stateFacts _).2.2)
  refine ⟨(completed s).1,?_,?_⟩
  · rw [e]; exact (stateFacts _).1
  · exact (congrArg readD e).trans (stateFacts _).2.1

theorem weaveCost (b : Bool) : charge (weave b) ⊆ keys := by
  have e (c : GCtx) : keptFrag gTwo _ _ (advance c) ⊆ keys := wireCost (secondRingWire secondCellIn)
  have z1 (c : GCtx) : keptFrag gTwo _ _ (.grid twoModulators (.tick1 c)) = ∅ := Finset.map_empty _
  have z2 (c : GCtx) : keptFrag gTwo _ _ (.grid twoModulators (.tick2 c)) = ∅ := Finset.map_empty _
  cases b <;> simp only [weave,charge,keptByFragments,z1,z2,Finset.empty_union,Finset.union_empty] <;>
    exact Finset.union_subset (e _) (Finset.union_subset (e _) (e _))

theorem segmentCost (q b : Bool) : charge (segment q b) ⊆ keys := by
  rw [segment,charge_append]
  apply Finset.union_subset _ (weaveCost _)
  have e : keptFrag gTwo _ _ (sense q) = ∅ := by cases q <;> exact Finset.map_empty _
  change keptFrag gTwo _ _ crossDrive ∪ (keptFrag gTwo _ _ (advance (0,0)) ∪
    (keptFrag gTwo _ _ showChange ∪ (keptFrag gTwo _ _ (sense q) ∪ ∅))) ⊆ keys
  rw [e,Finset.union_empty,Finset.union_empty]
  exact Finset.union_subset (wireCost _) (Finset.union_subset (wireCost _) (wireCost _))

end Seeker.Order
