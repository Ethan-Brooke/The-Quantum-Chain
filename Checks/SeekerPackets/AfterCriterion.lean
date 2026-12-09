import AfterScreen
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
namespace Seeker.After


def named (m : Memory) := ServingMotion.finish (FirstPairRecord.target site m)
def served (m : Memory) (F : JField) :=
  ServingMotion.finish (act (writer site) (ScaledService.fromField F m))

theorem blind (C : NNReal) (m : Memory) : ¬ follows C (named m) := by
  rw [admission,not_not]
  change screen (TwoWaysGrid.onlyAtJ site site (gainPair false TwoWays.singlet)) = zeroJ
  exact (screenDark TwoWays.singlet).mpr (by unfold Seeker.Ancestry.opposite; decide)

theorem oneLine (j : TwoWays.Joint2) (ok : gainPair false j ≠ zeroJ)
    (dark : Seeker.Ancestry.opposite j) :
    ∃ k : Amp, k ≠ (0,0) ∧ gainPair false j = CornerScalar.joint k TwoWays.singlet := by
  obtain ⟨re,im⟩ := dark
  refine ⟨(j.1.y,j.1.z),?_,?_⟩
  · intro h
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    apply ok
    simp [gainPair,zeroJ]
    omega
  · apply Prod.ext <;> apply Num4.ext <;>
      simp [gainPair,CornerScalar.joint,CornerScalar.num,TwoWays.singlet,TwoWays.cmul] <;> omega

theorem exactFinish (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (F : JField) (ok : gainPair false (F site site) ≠ zeroJ) :
    APFB01.physicalClass (InClass C gTwo) (served m F) =
      APFB01.physicalClass (InClass C gTwo) (named m) ↔ ¬ follows C (served m F) := by
  constructor
  · intro same
    have e := (classIff C _ _).mp same
    unfold follows
    rw [e]
    exact blind C m
  · intro impossible
    rw [admission,not_not] at impossible
    have h := (screenDark (F site site)).mp impossible
    obtain ⟨k,hk,eq⟩ := oneLine _ ok h
    obtain ⟨_,_,write,_,_,_,target,_⟩ :=
      ScaledService.service_from_scaled_filter C hc hr site F k hk eq m
    unfold served
    rw [← write.2]
    exact target

theorem exactOnInputs (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (j : TwoWays.Joint2) (ok : completes C hr m j) :
    APFB01.physicalClass (InClass C gTwo) (endState m j) =
      APFB01.physicalClass (InClass C gTwo) (named m) ↔ ¬ follows C (endState m j) :=
  exactFinish C hc hr m (arrival (TwoWaysGrid.onlyAtJ home home j))
    ((fullCriterion C hc hr m j).mp ok)

end Seeker.After
