import AfterCriterion
import AfterDistinguish
import AfterTrial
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


def sameClass (C : NNReal) (m : Memory) (s : St gTwo) :=
  APFB01.physicalClass (InClass C gTwo) s = APFB01.physicalClass (InClass C gTwo) (named m)

theorem calibrationLaw (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (a b c d : Amp) (ha : a ≠ 0) (hb : b ≠ 0) :
    (matchesTask C hr m a b c d ∧ sameClass C m (endState m (sparse a b c d true true))) ↔
      b = -quarter a ∧ c = quarter a ∧ d = a := by
  rw [← stricter C hc hr m a b c d ha hb]
  constructor
  · rintro ⟨k,l⟩
    exact ⟨k,(exactOnInputs C hc hr m _ ((k true true).mpr rfl)).mp l⟩
  · rintro ⟨k,l⟩
    exact ⟨k,(exactOnInputs C hc hr m _ ((k true true).mpr rfl)).mpr l⟩

theorem sortedFinishes (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    sameClass C m (endState m (calibrated i)) ∧ ¬ sameClass C m (endState m (control i)) := by
  obtain ⟨a,b,l,r⟩ := separation C hc hr m i
  exact ⟨(exactOnInputs C hc hr m _ a).mpr l, fun h => (exactOnInputs C hc hr m _ b).mp h r⟩

def readHome (i : Bool) : Word Fr gTwo gTwo :=
  .single (.grid _ (.rdPair (0,0) home i))

theorem readHomeIff (C : NNReal) (i : Bool) (s : St gTwo) :
    InClass C gTwo s ⟨gTwo,readHome i⟩ ↔ s.1.1 (TiedGrid.pairRec (0,0) home i) = true := by
  constructor
  · rintro ⟨⟨_,_,⟨h,_⟩,_⟩,_⟩
    exact h
  · intro h
    refine ⟨⟨_,_,⟨h,rfl⟩,rfl⟩,?_⟩
    change calibration gTwo (charge (readHome i)) ≤ C + 2
    simp [charge,readHome,Word.single,keptByFragments,keptFrag,TiedGrid.kf,calibration]
    exact le_trans (by norm_num : (1 : NNReal) ≤ 2) (le_add_of_nonneg_left zero_le)

theorem addedRecordMatters (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    ¬ sameClass C m (finalState m i i) := by
  intro h
  have e := (classIff C _ _).mp h
  have paid := (bookedRun C hc hr m i).2.2.1
  rw [addr,if_pos rfl] at paid
  have r := (readHomeIff C i (finalState m i i)).mpr paid
  rw [e,readHomeIff] at r
  change decide (TiedGrid.pairRec (0,0) home i = pairKey site) = true at r
  have ne : TiedGrid.pairRec (0,0) home i ≠ pairKey site := by cases i <;> decide
  exact ne (of_decide_eq_true r)

end Seeker.After
