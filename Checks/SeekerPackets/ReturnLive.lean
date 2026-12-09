import ReturnTransfer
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


def Live (s : St gTwo) : Prop :=
  s.1.1 (pairKey site) = true ∧ (∃ t, s = ServingMotion.finish t) ∧
    ∃ j : TwoWays.Joint2, s.1.2 = onlyAtJ site site j ∧ gainPair false j = j ∧ j ≠ zeroJ

def gateAt (s : St gTwo) := withBook s.1.1 s.2 (arrival s.1.2)
def renew (s : St gTwo) := ServingMotion.finish (CornerScalar.state k s)
def cls (C : NNReal) (s : St gTwo) := APFB01.physicalClass (InClass C gTwo) s

theorem kept (s : St gTwo) (ok : gainPair false (s.1.2 site site) ≠ zeroJ) :
    Live (ServingMotion.finish (act (writer site) s)) := by
  refine ⟨?_,⟨_,rfl⟩,gainPair false (s.1.2 site site),rfl,rfl,ok⟩
  change Function.update s.1.1 (pairKey site) true (pairKey site) = true
  exact Function.update_self ..

theorem nonzero (j : TwoWays.Joint2) (h : j ≠ zeroJ) :
    CornerScalar.joint k j ≠ zeroJ := by
  intro e
  simp [k,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,zeroJ] at e
  apply h
  apply Prod.ext <;> apply Num4.ext <;> simp only [zeroJ] <;> omega

theorem readmit (s : St gTwo) (h : Live s) :
    gainPair false ((gateAt s).1.2 site site) ≠ zeroJ ∧
    act (writer site) (gateAt s) = CornerScalar.state k s := by
  obtain ⟨paid,_,j,loc,form,nz⟩ := h
  have a : gainPair false (arrival s.1.2 site site) = CornerScalar.joint k j := by
    rw [loc,transfer,CornerScalar.project,form]
  constructor
  · change gainPair false (arrival s.1.2 site site) ≠ zeroJ
    rw [a]
    exact nonzero j nz
  · refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change Function.update s.1.1 (pairKey site) true = s.1.1
      funext r
      by_cases e : r = pairKey site
      · subst r; simpa using paid.symm
      · simp [Function.update_of_ne e]
    · change onlyAtJ site site (gainPair false (arrival s.1.2 site site)) =
        CornerScalar.field k s.1.2
      rw [a,CornerScalar.localized,loc]

theorem survives (s : St gTwo) (h : Live s) : Live (renew s) := by
  have r := kept _ (readmit s h).1
  rw [(readmit s h).2] at r
  exact r

theorem sameClassAgain (C : NNReal) (s : St gTwo) (h : Live s) :
    cls C (renew s) = cls C s := by
  have e : renew s = CornerScalar.state k (ServingMotion.finish s) := rfl
  rw [e]
  refine (CornerScalar.physical C k (by decide) (ServingMotion.finish s)).trans ?_
  obtain ⟨t,ht⟩ := h.2.1
  subst s
  exact (ServiceMemory.same_after_service_iff C (ServingMotion.finish t) t rfl).mpr
    (fun j => congrArg LawsOfForm.value (ServiceMemory.inside_through_service t j))

theorem unchangedBook (s : St gTwo) : (renew s).1.1 = s.1.1 := rfl

end Seeker.Return
