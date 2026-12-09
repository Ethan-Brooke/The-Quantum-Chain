import ReturnLive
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


def satisfies (C : NNReal) (hr : Respects C) (s : St gTwo) :=
  ∀ t ∈ (alignTwo C hr site).carried, t.val (cls C s) = true

theorem cycleServes (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (live : Live s) :
    WriterBoundary.ServesAt C hr (gateAt s) (CornerScalar.state k s) ∧
    Executes step run s (renew s) ∧ InClass C gTwo s protocol.val ∧
    satisfies C hr (renew s) ∧
    (∀ d : Dist gTwo, supportOf gTwo protocol d = supportOf gTwo (pKeepTwo site) d) ∧
    protocol ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    resource gTwo protocol.val = resource gTwo (pKeepTwo site).val ∧
    calibration gTwo (resource gTwo protocol.val) = 3 := by
  obtain ⟨ok,hit⟩ := readmit s live
  have server := (FullLinkedService.service_iff C hc hr (gateAt s)).mpr ok
  rw [hit] at server
  obtain ⟨introRun,flight⟩ := bookedFlight s.1.1 s.2 s.1.2
  have last : Executes step JointTicks.run (withBook s.1.1 s.2 (earlier s.1.2)) (renew s) :=
    (executes_append step JointTicks.ticks (writeServe site) _ _).mpr ⟨_,flight,server.2.2.1⟩
  have full : Executes step run s (renew s) :=
    (executes_append step pre JointTicks.run _ _).mpr ⟨_,introRun,last⟩
  obtain ⟨support,joint⟩ := wholeTask C hr
  refine ⟨server,full,⟨⟨_,full⟩,?_⟩,server.2.2.2.2.2.1,support,joint,bill,?_⟩
  · rw [bill]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [bill]
    exact ServingMotion.exact_bill site

def rounds : ℕ → Word Fr gTwo gTwo
  | 0 => .nil _
  | n+1 => (rounds n).append run
def after : ℕ → St gTwo → St gTwo
  | 0,s => s
  | n+1,s => renew (after n s)

theorem repeatLive (s : St gTwo) (l : Live s) (n : ℕ) : Live (after n s) := by
  induction n with
  | zero => exact l
  | succ n ih => exact survives _ ih

theorem repeated (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (live : Live s) (n : ℕ) :
    Executes step (rounds n) s (after n s) ∧ cls C (after n s) = cls C s ∧
    (after n s).1.1 = s.1.1 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have l := repeatLive s live n
    exact ⟨(executes_append step (rounds n) run _ _).mpr
      ⟨_,ih.1,(cycleServes C hc hr _ l).2.1⟩,(sameClassAgain C _ l).trans ih.2.1,ih.2.2⟩

theorem count (n : ℕ) :
    charge (rounds (n+1)) = resource gTwo (pKeepTwo site).val := by
  have eq : charge run = resource gTwo (pKeepTwo site).val := bill
  induction n with
  | zero =>
    rw [rounds,rounds,charge_append,eq]
    exact Finset.empty_union _
  | succ n ih =>
    rw [rounds,charge_append,ih,eq,Finset.union_self]

theorem everyRound (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (s : St gTwo) (live : Live s) (n : ℕ) :
    InClass C gTwo s ⟨gTwo,rounds (n+1)⟩ ∧
    satisfies C hr (after (n+1) s) ∧
    calibration gTwo (charge (rounds (n+1))) = 3 := by
  have task := (cycleServes C hc hr _ (repeatLive s live n)).2.2.2.1
  refine ⟨⟨⟨_,(repeated C hc hr s live (n+1)).1⟩,?_⟩,task,?_⟩
  · change calibration gTwo (charge (rounds (n+1))) ≤ _
    rw [count]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [count]
    exact ServingMotion.exact_bill site

theorem neverFresh {g : Ctx} (w : Word Fr gTwo g) {s : St gTwo} {z : St g}
    (live : Live s) (go : Executes step w s z) : z.1.1 (pairKey site) = true :=
  GridInterface.book_monotone w go _ live.1

end Seeker.Return
