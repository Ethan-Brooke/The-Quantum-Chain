import ContactService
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
namespace Seeker.Origin

open APFMark.Inside (twoModulators)
set_option maxRecDepth 12000

def pre : Word Fr gTwo gTwo :=
  TicksBeforePair.ticks.append (SourceHandoff.ingress.append
    (SourceHandoff.ingress.append SourceHandoff.ingress))
def run : Word Fr gTwo gTwo := pre.append JointTicks.run
def otherLap : Word TiedGrid.Fr (0,0) (0,0) :=
  .cons (.tick2 (0,0)) (.cons (.tick2 (0,1)) (.cons (.tick2 (0,2)) (.nil _)))

def protocol : Pr gTwo :=
  ⟨⟨gTwo,run⟩, by
    let gw : Word TiedGrid.Fr (0,0) (0,0) :=
      TicksBeforePair.gridTicks.append (otherLap.append (otherLap.append (otherLap.append
        (JointTicks.gridTicks.append (.cons (.mkPair (0,0) site false) (TiedGrid.pKeep site).val.2)))))
    refine ⟨⟨(0,0),gw⟩,?_,(APFMark.Words.pOf twoModulators
      (APFMark.Inside.marksAt twoModulators Finset.univ)).val,Subtype.property _,rfl⟩
    intro r hr
    change r ∈ ((∅ : Finset _) ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ ({pairKey site} ∪ ({pairKey site} ∪ ∅)))))))))))))))))))) at hr
    have key : r = pairKey site := by simpa using hr
    exact ⟨Sum.inr (site,false),key⟩⟩

theorem free : charge pre = ∅ := by
  rw [pre,charge_append,charge_append,charge_append,TicksBeforePair.free,SourceHandoff.free]
  simp

theorem bill : resource gTwo protocol.val = resource gTwo (pKeepTwo site).val := by
  change charge (pre.append JointTicks.run) = _
  rw [charge_append,free,Finset.empty_union]
  exact JointTicks.resource_identical

theorem wholeTask (C : NNReal) (hr : Respects C) :
    (∀ d : Dist gTwo, supportOf gTwo protocol d = supportOf gTwo (pKeepTwo site) d) ∧
    protocol ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried := by
  have e : maint gTwo protocol = maint gTwo (pKeepTwo site) :=
    congrArg (fun rs : Finset (Rec gTwo) => (rs : Set (Rec gTwo))) bill
  have s (d : Dist gTwo) : supportOf gTwo protocol d = supportOf gTwo (pKeepTwo site) d := by
    simp only [supportOf,e]
  refine ⟨s,?_⟩
  intro t ht
  obtain ⟨u,sub,read,use⟩ := InstalledUse.full_joint_with_actual_use C hr site t ht
  exact ⟨u,e.symm ▸ sub,read,use.trans (s _).symm⟩

end Seeker.Origin
