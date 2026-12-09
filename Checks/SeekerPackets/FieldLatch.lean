import ControlNetwork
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
namespace Seeker.FieldGate


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

def signal (s : St gTwo) := (R s).1
def rails : Wire twoModulators.dims :=
  (fun i => if i.val = 0 then .var 11 else .cross (.var 11), fun j => .var (2+j.val))
def put : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators rails)
def sense (b : Bool) : Fr gTwo gTwo :=
  .marks (0,0) (.read twoModulators (if b then 0 else 1))
def latch (s : St gTwo) := act put s
def arm (b : Bool) : Word Fr gTwo gTwo := .cons put (.cons (sense b) Control.keeper)
def reset (s : St gTwo) := ServingMotion.finish (latch s)

theorem display (s : St gTwo) :
    (latch s).1 = s.1 ∧ (latch s).2.2 = s.2.2 ∧
    value ((latch s).2.1 0) = signal s ∧ value ((latch s).2.1 1) = (!signal s) ∧
    (dMarksTwo 1).val (latch s) = (!signal s) := by
  refine ⟨rfl,?_,rfl,rfl,?_⟩
  · funext j
    exact APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell twoModulators.dims s.2 j
  · change ((!signal s) || (!signal s)) = _
    cases signal s <;> rfl

theorem select (s : St gTwo) (b : Bool) : runs (sense b) (latch s) ↔ b = signal s := by
  cases b
  · change value ((latch s).2.1 1) = true ↔ _
    rw [(display s).2.2.2.1]
    cases signal s <;> decide
  · change value ((latch s).2.1 0) = true ↔ _
    rw [(display s).2.2.1]
    exact eq_comm

theorem equipped (s : St gTwo) (live : Live s) :
    Live (reset s) ∧ (reset s).1 = s.1 ∧ signal (reset s) = signal s ∧
    ∀ C : NNReal, cls C (reset s) = cls C s := by
  refine ⟨⟨live.1,⟨_,rfl⟩,live.2.2⟩,rfl,rfl,?_⟩
  intro C
  obtain ⟨t,eq⟩ := live.2.1
  subst s
  apply (ServiceMemory.same_after_service_iff C (latch (ServingMotion.finish t)) t rfl).mpr
  intro j
  rw [(display _).2.1,ServiceMemory.inside_through_service]

theorem armed (s t : St gTwo) (live : Live s) (b : Bool) :
    Executes step (arm b) s t ↔ b = signal s ∧ t = reset s := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨ok,rfl⟩,rest⟩
    have eq : act (sense b) (latch s) = latch s := by cases b <;> rfl
    change Executes step Control.keeper (act (sense b) (latch s)) t at rest
    rw [eq] at rest
    exact ⟨(select s b).mp ok,((ServingMotion.executes_iff site (latch s) t).mp rest).2⟩
  · rintro ⟨a,rfl⟩
    have eq : latch s = act (sense b) (latch s) := by cases b <;> rfl
    exact ⟨latch s,⟨trivial,rfl⟩,latch s,⟨(select s b).mpr a,eq⟩,
      (ServingMotion.executes_iff site (latch s) _).mpr ⟨live.1,rfl⟩⟩

theorem armBill (b : Bool) : charge (arm b) = resource gTwo (pKeepTwo site).val := by
  have sub : keptFrag gTwo gTwo gTwo put ⊆ resource gTwo (pKeepTwo site).val := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    rw [ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have read : keptFrag gTwo gTwo gTwo (sense b) = ∅ := by
    cases b <;> exact Finset.map_empty _
  change keptFrag gTwo _ _ put ∪ (keptFrag gTwo _ _ (sense b) ∪ resource gTwo (pKeepTwo site).val) = _
  rw [read,Finset.empty_union,Finset.union_eq_right.mpr sub]

end Seeker.FieldGate
