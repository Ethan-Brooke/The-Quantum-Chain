import ControlRead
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
namespace Seeker.Back


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockFirstWire knockFirst firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open Seeker.Control (choose bitChoose)
def controlled : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    choose (.var 11) (knockFirstWire.2 j) (.var (2+j.val)))
def pulse : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators controlled)
def respond (s : St gTwo) := act pulse s
def model (s : St gTwo) : Memory := if (R s).1 then knockFirst s.2 else s.2

theorem cellLaw (s : St gTwo) (j : Fin 18) :
    value ((respond s).2.2 j) = value ((model s).2 j) := by
  change bit (choose (.var 11) (knockFirstWire.2 j) (.var (2+j.val))) s = _
  rw [bitChoose]
  have old : bit (.var (2+j.val)) s = value (s.2.2 j) :=
    congrArg value (APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell twoModulators.dims s.2 j)
  have next : bit (knockFirstWire.2 j) s = value ((knockFirst s.2).2 j) :=
    congrArg (fun z : Memory => value (z.2 j))
      (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two s.2).1
  rw [old,next,show bit (.var 11) s = (R s).1 from rfl,model]
  cases (R s).1 <;> rfl

theorem onRings (s : St gTwo) :
    R (respond s) = R s ∧
    L (respond s) = if (R s).1 then
      readsCell (APFMark.Inside.knockIn APFMark.Inside.cellIn (firstOf s.2)) else L s := by
  have a : R (respond s) = readsCell (secondOf (model s)) := by
    apply Prod.ext
    · exact cellLaw s 9
    · funext i
      exact cellLaw s ⟨i.succ.val+9,by omega⟩
  have b : L (respond s) = readsCell (firstOf (model s)) := by
    apply Prod.ext
    · exact cellLaw s 0
    · funext i
      exact cellLaw s ⟨i.succ.val,by omega⟩
  have k := APFMark.Wired.a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part s.2
  rw [a,b,model]
  cases (R s).1
  · exact ⟨rfl,rfl⟩
  · simp only [if_true,k.1,k.2]
    exact ⟨rfl,trivial⟩

theorem signedAction (s : St gTwo) (r : held (L s)) :
    held (L (respond s)) ∧ rightD (respond s) = rightD s ∧
    leftD (respond s) = if (R s).1 then J (leftD s) else leftD s := by
  have t := APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs (firstOf s.2) r
  change _ ∧ readD (R (respond s)) = _ ∧ readD (L (respond s)) = _
  rw [(onRings s).1,(onRings s).2]
  cases (R s).1
  · exact ⟨r,rfl,rfl⟩
  · exact ⟨t.1,rfl,Prod.ext t.2.1 t.2.2⟩


def ready (s : St gTwo) := ServingMotion.finish (respond s)
def done (s : St gTwo) := renew (ready s)
def one : Word Fr gTwo gTwo := .cons pulse (Seeker.Control.keeper.append run)
theorem pulseLive (s t : St gTwo) (live : Live s) (e : t.1 = s.1) :
    Live (ready t) := by
  have same : (ready t).1 = s.1 := e
  refine ⟨?_,⟨_,rfl⟩,?_⟩
  · rw [same]; exact live.1
  · rw [same]; exact live.2.2

theorem oneService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s t : St gTwo) (live : Live s) (e : t.1 = s.1) :
    Executes step one t (done t) ∧ Executes step run (ready t) (done t) ∧
    Live (done t) ∧ satisfies C hr (done t) ∧ (done t).1 = (renew s).1 ∧
    cls C (done t) = cls C (ready t) := by
  have h := pulseLive s t live e
  have a := cycleServes C hc hr _ h
  have paid : (respond t).1.1 (pairKey site) = true := h.1
  refine ⟨⟨_,⟨trivial,rfl⟩,(executes_append step _ _ _ _).mpr
    ⟨ready t,(ServingMotion.executes_iff site _ _).mpr ⟨paid,rfl⟩,a.2.1⟩⟩,a.2.1,
    survives _ h,a.2.2.2.1,?_,sameClassAgain C _ h⟩
  exact ResponseDependence.same_grid_after_response run (x := ready t) (y := s)
    e a.2.1 (cycleServes C hc hr s live).2.1

theorem retain (s : St gTwo) : L (done s) = L (respond s) ∧ R (done s) = R (respond s) := by
  constructor <;> apply Prod.ext
  · rfl
  · funext j; fin_cases j <;> rfl
  · rfl
  · funext j; fin_cases j <;> rfl

theorem heldStep (s : St gTwo) (r : held (L s)) :
    R (done s) = R s ∧ held (L (done s)) ∧
    leftD (done s) = if (R s).1 then J (leftD s) else leftD s := by
  obtain ⟨ok,_,turn⟩ := signedAction s r
  refine ⟨(retain s).2.trans (onRings s).1,?_,?_⟩
  · rw [(retain s).1]; exact ok
  · change readD (L (done s)) = _
    rw [(retain s).1]
    exact turn


theorem cost : charge one = resource gTwo (pKeepTwo site).val := by
  have sub : keptFrag gTwo gTwo gTwo pulse ⊆ resource gTwo (pKeepTwo site).val := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    rw [ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  change keptFrag gTwo _ _ pulse ∪ charge (Seeker.Control.keeper.append run) = _
  have e : charge run = resource gTwo (pKeepTwo site).val := bill
  rw [charge_append,e,show charge Seeker.Control.keeper = resource gTwo (pKeepTwo site).val from rfl,
    Finset.union_self,Finset.union_eq_right.mpr sub]

end Seeker.Back
