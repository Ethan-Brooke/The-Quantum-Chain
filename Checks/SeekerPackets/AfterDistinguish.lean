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


def calibrated (i : Bool) := ports i i
def control (i : Bool) := sparse (1,0) (1,0) (0,1) (0,1) i i

theorem seen (C : NNReal) (m : Memory) (i : Bool) :
    ¬ follows C (endState m (calibrated i)) ∧ follows C (endState m (control i)) := by
  rw [diagnosis,diagnosis,not_not]
  unfold calibrated control
  rw [← chosen]
  have a := extraCondition (0,-2) (-2,0) (2,0) (0,-2) ⟨rfl,rfl⟩
  have b := extraCondition (1,0) (1,0) (0,1) (0,1) ⟨rfl,rfl⟩
  cases i
  · rw [a.2,b.2]
    decide
  · rw [a.1,b.1]
    decide

theorem distinct (C : NNReal) (m : Memory) (i : Bool) :
    APFB01.physicalClass (InClass C gTwo) (endState m (calibrated i)) ≠
    APFB01.physicalClass (InClass C gTwo) (endState m (control i)) := by
  intro h
  have e := (classIff C _ _).mp h
  obtain ⟨l,r⟩ := seen C m i
  apply l
  unfold follows at *
  rw [e]
  exact r

theorem sameData (m : Memory) (F G : JField) :
    let y := fun H => ServingMotion.finish (act (writer site) (ScaledService.fromField H m))
    (y F).1.1 = (y G).1.1 ∧ (y F).2 = (y G).2 := ⟨rfl,rfl⟩

theorem sameRecords (m : Memory) (i : Bool) :
    (endState m (calibrated i)).1.1 = (endState m (control i)).1.1 ∧
    (endState m (calibrated i)).2 = (endState m (control i)).2 :=
  sameData m (arrival (TwoWaysGrid.onlyAtJ home home (calibrated i)))
    (arrival (TwoWaysGrid.onlyAtJ home home (control i)))

theorem separation (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    completes C hr m (calibrated i) ∧ completes C hr m (control i) ∧
    ¬ follows C (endState m (calibrated i)) ∧ follows C (endState m (control i)) := by
  have a := (taskForcesTurns C hc hr m (0,-2) (-2,0) (2,0) (0,-2)
    (by decide) (by decide)).mpr ⟨rfl,rfl⟩
  unfold calibrated
  rw [← chosen]
  exact ⟨(a i i).mpr rfl,((otherService C hc hr m).1 i i).mpr rfl,
    by rw [chosen]; exact seen C m i⟩

theorem stricter (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (a b c d : Amp) (ha : a ≠ 0) (hb : b ≠ 0) :
    (matchesTask C hr m a b c d ∧ ¬ follows C (endState m (sparse a b c d true true))) ↔
      b = -quarter a ∧ c = quarter a ∧ d = a := by
  rw [diagnosis,not_not,taskAndSinglet C hc hr m a b c d ha hb]

theorem outside : newKey ∉ resource gTwo protocol.val := by
  rw [bill,ServingMotion.original_records]
  intro h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨_,hk,e⟩ := Finset.mem_map.mp h
    obtain rfl := Finset.mem_singleton.mp hk
    cases e
  · obtain ⟨_,_,e⟩ := Finset.mem_map.mp h
    cases e

theorem extendedPrice : calibration gTwo (charge (run.append check)) = 4 := by
  rw [charge_append,price,Finset.union_singleton]
  change calibration gTwo (insert newKey (resource gTwo protocol.val)) = _
  have k := ServingMotion.exact_bill site
  rw [← bill] at k
  unfold calibration at *
  rw [Finset.card_insert_of_notMem outside,Nat.cast_add,Nat.cast_one,k]
  norm_num

end Seeker.After
