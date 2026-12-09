import ControlWire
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

def ready (s : St gTwo) := ServingMotion.finish (respond s)
def done (s : St gTwo) := renew (ready s)
def keeper : Word Fr gTwo gTwo := (pKeepTwo site).val.2
def one : Word Fr gTwo gTwo := .cons pulse (keeper.append run)
def forward := (pass order).append one
def result (s : St gTwo) := done (settled s)

theorem billing :
    charge one = resource gTwo (pKeepTwo site).val ∧
    charge forward = resource gTwo (pKeepTwo site).val := by
  have sub : keptFrag gTwo gTwo gTwo pulse ⊆ resource gTwo (pKeepTwo site).val := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    rw [ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have cost : charge one = resource gTwo (pKeepTwo site).val := by
    change keptFrag gTwo _ _ pulse ∪ charge (keeper.append run) = _
    have e : charge run = resource gTwo (pKeepTwo site).val := bill
    rw [charge_append,e,show charge keeper = resource gTwo (pKeepTwo site).val from rfl,
      Finset.union_self,Finset.union_eq_right.mpr sub]
  rw [forward,charge_append,(pairRun order (occTwo site)).2.1,Finset.empty_union]
  exact ⟨cost,cost⟩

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

theorem service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (live : Live s) :
    Executes step forward s (result s) ∧ InClass C gTwo s ⟨gTwo,forward⟩ ∧
    Executes step run (ready (settled s)) (result s) ∧
    Live (result s) ∧ satisfies C hr (result s) ∧ (result s).1 = (renew s).1 ∧
    cls C (result s) = cls C (ready (settled s)) ∧
    (∀ d : Dist gTwo, supportOf gTwo protocol d = supportOf gTwo (pKeepTwo site) d) ∧
    protocol ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    calibration gTwo (charge forward) = 3 := by
  obtain ⟨go,_,grid,_⟩ := pairRun order s
  obtain ⟨ok,orig,alive,all,same,clsEq⟩ := oneService C hc hr s (settled s) live grid
  have w : Executes step forward s (result s) :=
    (executes_append step _ _ _ _).mpr ⟨_,go,ok⟩
  obtain ⟨support,joint⟩ := wholeTask C hr
  refine ⟨w,⟨⟨_,w⟩,?_⟩,orig,alive,all,same,clsEq,support,joint,?_⟩
  · change calibration gTwo (charge forward) ≤ _
    rw [billing.2]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [billing.2]; exact ServingMotion.exact_bill site

theorem retain (s : St gTwo) : L (done s) = L (respond s) ∧ R (done s) = R (respond s) := by
  constructor <;> apply Prod.ext
  · rfl
  · funext j; fin_cases j <;> rfl
  · rfl
  · funext j; fin_cases j <;> rfl

end Seeker.Control
