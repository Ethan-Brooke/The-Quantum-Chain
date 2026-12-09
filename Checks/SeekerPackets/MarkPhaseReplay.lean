import MarkPhaseTwin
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
namespace Seeker.MarkPhase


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

open APFOne.FirstPairRecord (start fullProtocol)

theorem replay {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (budget : charge w ⊆ keys) (go : Executes step w x y) :
    Executes step w (twin x) (twin y) := by
  induction w with
  | nil => cases go; rfl
  | cons f w ih =>
    obtain ⟨_,⟨ok,rfl⟩,rest⟩ := go
    obtain ⟨allow,eq⟩ := fragment f x (Finset.Subset.trans Finset.subset_union_left budget)
    exact ⟨_,⟨allow.mpr ok,eq.symm⟩,ih (Finset.Subset.trans Finset.subset_union_right budget) rest⟩

theorem flipRun {h : Ctx} (w : Word Fr gTwo h) (b : Bool) (m : Memory) {y : St h}
    (budget : charge w ⊆ keys) (go : Executes step w (start site b m) y) :
    Executes step w (start site (!b) m) (twin y) := by
  have r := replay w budget go
  rw [twinStart] at r
  exact r

theorem paidProfile (C : NNReal) {h : Ctx} (w : Word Fr gTwo h) (m : Memory)
    (budget : charge w ⊆ keys) :
    InClass C gTwo (start site false m) ⟨h,w⟩ ↔ InClass C gTwo (start site true m) ⟨h,w⟩ := by
  constructor
  · rintro ⟨⟨y,go⟩,b⟩
    exact ⟨⟨_,flipRun w false m budget go⟩,b⟩
  · rintro ⟨⟨y,go⟩,b⟩
    exact ⟨⟨_,flipRun w true m budget go⟩,b⟩

theorem firstDecision (w : Word Fr gTwo gTwo) (b : Bool) (m : Memory) {y : Room}
    (budget : charge w ⊆ keys) (go : Executes step w (start site b m) y) :
    Executes step w (start site (!b) m) (twin y) ∧
    (runs (writer site) (twin y) ↔ runs (writer site) y) ∧
    act (writer site) (twin y) = act (writer site) y :=
  ⟨flipRun w b m budget go,atPair y,(pairSame y).1⟩

theorem paidCollapse {h : Ctx} (w : Word Fr gTwo h) (b : Bool) (m : Memory) {y : St h}
    (budget : charge w ⊆ keys) (go : Executes step w (start site b m) y)
    (recorded : y.1.1 (pairKey site) = true) :
    Executes step w (start site (!b) m) y := by
  have field := formation_field site w _ _ budget go (by intro e; cases e) recorded
  have eq : twin y = y := Prod.ext (Prod.ext rfl (flightFixed field)) rfl
  exact eq ▸ flipRun w b m budget go

theorem sameServer (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (w : Word Fr gTwo gTwo) (b : Bool) (m : Memory) {y : Room}
    (budget : charge w ⊆ keys) (go : Executes step w (start site b m) y)
    (ready : runs (writer site) y) :
    let u := w.append (fullProtocol site).val.2
    let cut := act (writer site) y
    WriterBoundary.ServesAt C hr y cut ∧ WriterBoundary.ServesAt C hr (twin y) cut ∧
    (∀ flag, Executes step u (start site flag m) (ServingMotion.finish cut)) ∧
    charge u = keys ∧ calibration gTwo (charge u) = 3 := by
  obtain ⟨other,guard,eq⟩ := firstDecision w b m budget go
  have a := (FullLinkedService.service_iff C hc hr y).mpr ready
  have d := (FullLinkedService.service_iff C hc hr (twin y)).mpr (guard.mpr ready)
  rw [eq] at d
  have price : charge (w.append (fullProtocol site).val.2) = keys := by
    have e : charge (fullProtocol site).val.2 = keys := bill_at_every_phase 0 site
    rw [charge_append,e,Finset.union_eq_right.mpr budget]
  refine ⟨a,d,?_,price,?_⟩
  · intro flag
    by_cases e : flag = b
    · subst flag
      exact (executes_append step _ _ _ _).mpr ⟨_,go,a.2.2.1⟩
    · have e' : flag = !b := by cases flag <;> cases b <;> first | rfl | exact False.elim (e rfl)
      rw [e']
      exact (executes_append step _ _ _ _).mpr ⟨_,other,d.2.2.1⟩
  · rw [price]; exact ServingMotion.exact_bill site

end Seeker.MarkPhase
