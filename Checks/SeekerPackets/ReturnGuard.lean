import ReturnSettle
import ReturnCycle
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
namespace Seeker.Return


open APFOne.ReadAfterService (reads_after_full_service)
open LawsOfForm (Expr)

def gated (e : Expr) := (pass order).append ((probeAt e).append run)
def atGate (s : St gTwo) (e : Expr) := checked e (settled s)
def admits (C : NNReal) (s : St gTwo) (e : Expr) :=
  InClass C gTwo s ⟨gTwo,gated e⟩

theorem gateBill (e : Expr) : charge (gated e) = resource gTwo protocol.val := by
  have k : charge run = resource gTwo protocol.val := rfl
  rw [gated,charge_append,charge_append,(pairRun order (occTwo site)).2.1,sameThree,k,Finset.empty_union,Finset.union_self]

theorem checkedRings (s : St gTwo) (e : Expr) :
    L (checked e s) = L s ∧ R (checked e s) = R s := by
  constructor <;> apply Prod.ext
  · rfl
  · funext j; fin_cases j <;> rfl
  · rfl
  · funext j; fin_cases j <;> rfl

theorem gateData (s : St gTwo) (e : Expr) :
    (atGate s e).1 = s.1 ∧ L (atGate s e) = L (settled s) ∧ R (atGate s e) = R (settled s) :=
  ⟨(checkedData (settled s) e).1.trans (pairRun order s).2.2.1,checkedRings (settled s) e⟩

theorem gateLive (s : St gTwo) (live : Live s) (e : Expr) : Live (atGate s e) := by
  refine ⟨?_,⟨_,rfl⟩,?_⟩
  · rw [(gateData s e).1]
    exact live.1
  · rw [(gateData s e).1]
    exact live.2.2

theorem exactGate (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (h : Live s) (e : Expr) :
    admits C s e ↔ bit e (ServingMotion.finish (settled s)) = true := by
  obtain ⟨sweep,_,grid,_,_⟩ := pairRun order s
  have paid : (settled s).1.1 (pairKey site) = true := by
    unfold settled
    rw [grid]
    exact h.1
  obtain ⟨_,go,iffRead,cost⟩ := reads_after_full_service C hc site e (settled s) paid
  constructor
  · rintro ⟨⟨last,exec⟩,_⟩
    obtain ⟨a,init,tail⟩ :=
      (executes_append step (pass order) ((probeAt e).append run) s last).mp exec
    have eq := endpoint _ init sweep
    subst a
    obtain ⟨t,probe,_⟩ := (executes_append step (probeAt e) run _ _).mp tail
    apply iffRead.mp
    refine ⟨⟨_,probe⟩,?_⟩
    rw [cost]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · intro yes
    have next := (cycleServes C hc hr _ (gateLive s h e)).2.1
    refine ⟨⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,sweep,(executes_append step _ _ _ _).mpr ⟨_,go.mpr yes,next⟩⟩⟩,?_⟩
    change calibration gTwo (charge (gated e)) ≤ _
    rw [gateBill,bill]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

theorem threeTests (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (h : Live s) :
    (admits C s leftWire ↔ (L s).1 = true) ∧
    (admits C s rightWire ↔ (R s).1 = true) ∧
    (admits C s agreeWire ↔ (L s).1 = (R s).1) := by
  obtain ⟨l,r,l0,r0⟩ := bothSettled s
  obtain ⟨a,b⟩ := onHeld (settled s) l r
  change bit leftWire _ = (L (settled s)).1 at a
  change bit rightWire _ = (R (settled s)).1 at b
  rw [exactGate C hc hr s h,exactGate C hc hr s h,exactGate C hc hr s h,
    agreeWire,eqBit,a,b,l0,r0,beq_iff_eq]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

end Seeker.Return
