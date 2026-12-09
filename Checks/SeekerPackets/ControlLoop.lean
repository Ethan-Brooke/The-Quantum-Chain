import ControlService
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

def four (s : St gTwo) := respond (respond (respond (respond s)))
def loop : Word Fr gTwo gTwo := .cons pulse (.cons pulse (.cons pulse one))
def closed (s : St gTwo) := renew (ServingMotion.finish (four s))

theorem restore (s : St gTwo) (h : held (R s)) :
    L (four s) = L s ∧ R (four s) = R s := by
  let u := respond s
  let v := respond u
  let w := respond v
  have a : L u = L s := (onRings s).1
  have b : L v = L s := (onRings u).1.trans a
  have c : L w = L s := (onRings v).1.trans b
  obtain ⟨hu,_,au⟩ := signedAction s h
  obtain ⟨hv,_,av⟩ := signedAction u hu
  obtain ⟨hw,_,aw⟩ := signedAction v hv
  obtain ⟨hz,_,az⟩ := signedAction w hw
  have e : rightD (respond w) = rightD s := by
    rw [az,c,aw,b,av,a,au]
    cases (L s).1
    · rfl
    · have q (x : D) : J (J (J (J x))) = x := by
        rcases x with ⟨i,j⟩
        cases i <;> cases j <;> rfl
      exact q _
  refine ⟨(onRings w).1.trans c,?_⟩
  exact (Seeker.Core.normal _ hz).symm.trans
    ((congrArg Seeker.RingTest.state e).trans (Seeker.Core.normal _ h))

theorem allInside (s t : St gTwo) (a : L s = L t) (b : R s = R t) :
    ∀ j : ServiceMemory.Inside, value (s.2.2 j) = value (t.2.2 j) := by
  have left (i : Fin 8) := congrArg (fun z : GateOrder.RingState => z.2 i) a
  have right (i : Fin 8) := congrArg (fun z : GateOrder.RingState => z.2 i) b
  intro j
  change Fin 18 at j
  fin_cases j
  · exact congrArg Prod.fst a
  · exact left 0
  · exact left 1
  · exact left 2
  · exact left 3
  · exact left 4
  · exact left 5
  · exact left 6
  · exact left 7
  · exact congrArg Prod.fst b
  · exact right 0
  · exact right 1
  · exact right 2
  · exact right 3
  · exact right 4
  · exact right 5
  · exact right 6
  · exact right 7

theorem loopPrice : charge loop = resource gTwo (pKeepTwo site).val := by
  have sub : keptFrag gTwo gTwo gTwo pulse ⊆ resource gTwo (pKeepTwo site).val := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    rw [ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  let f := keptFrag gTwo gTwo gTwo pulse
  change f ∪ (f ∪ (f ∪ charge one)) = _
  have eq : f ∪ resource gTwo (pKeepTwo site).val = resource gTwo (pKeepTwo site).val :=
    Finset.union_eq_right.mpr sub
  rw [billing.1,eq,eq,eq]

theorem roundTrip (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : St gTwo)
    (live : Live s) (h : held (R s)) :
    Executes step loop s (closed s) ∧ InClass C gTwo s ⟨gTwo,loop⟩ ∧
    Executes step run (ServingMotion.finish (four s)) (closed s) ∧
    satisfies C hr (closed s) ∧ (closed s).1 = (renew s).1 ∧
    cls C (closed s) = cls C s ∧ calibration gTwo (charge loop) = 3 := by
  obtain ⟨ok,orig,_,task,grid,e⟩ := oneService C hc hr s (respond (respond (respond s))) live rfl
  have exec : Executes step loop s (closed s) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,ok⟩
  refine ⟨exec,⟨⟨_,exec⟩,?_⟩,orig,task,grid,e.trans ?_,?_⟩
  · change calibration gTwo (charge loop) ≤ _
    rw [loopPrice]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · obtain ⟨l,r⟩ := restore s h
    have inside := allInside _ _ l r
    obtain ⟨t,eq⟩ := live.2.1
    subst s
    apply (ServiceMemory.same_after_service_iff C (four (ServingMotion.finish t)) t rfl).mpr
    intro j
    exact (inside j).trans (congrArg value (ServiceMemory.inside_through_service t j))
  · rw [loopPrice]; exact ServingMotion.exact_bill site

end Seeker.Control
