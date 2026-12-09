import AncestryLink
import AncestryPhase
import AncestryWhole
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
namespace Seeker.Ancestry


-- No singlet requirement is included in the definition of exact service.
def matchesTask (C : NNReal) (hr : Respects C) (m : Memory) (a b c d : Amp) : Prop :=
  ∀ i j, completes C hr m (sparse a b c d i j) ↔ i = j

theorem taskForcesTurns (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (a b c d : Amp) (ha : a ≠ 0) (hb : b ≠ 0) :
    matchesTask C hr m a b c d ↔ c = quarter a ∧ d = quarter b := by
  rw [← twoDark]
  unfold matchesTask
  simp only [fullCriterion C hc hr]
  constructor
  · intro h
    exact ⟨Classical.byContradiction fun k => (by decide : true ≠ false) ((h true false).mp k),
      Classical.byContradiction fun k => (by decide : false ≠ true) ((h false true).mp k)⟩
  · rintro ⟨left,right⟩ i j
    cases i <;> cases j
    · rw [ne_eq,(diagonal a b c d).2]
      simp [hb]
    · simp [right]
    · simp [left]
    · rw [ne_eq,(diagonal a b c d).1]
      simp [ha]

theorem taskAndSinglet (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (a b c d : Amp) (ha : a ≠ 0) (hb : b ≠ 0) :
    (matchesTask C hr m a b c d ∧ opposite (observed (sparse a b c d true true))) ↔
    b = -quarter a ∧ c = quarter a ∧ d = a := by
  rw [taskForcesTurns C hc hr m a b c d ha hb,← twoDark,and_assoc,allCalibrations]

-- Same comparison, same full service and addresses. Neither positive has a singlet.
theorem otherService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    matchesTask C hr m (1,0) (1,0) (0,1) (0,1) ∧
      ∀ i, ¬ opposite (observed (sparse (1,0) (1,0) (0,1) (0,1) i i)) := by
  have h : ((0,1) : Amp) = quarter (1,0) ∧ ((0,1) : Amp) = quarter (1,0) := ⟨rfl,rfl⟩
  have e := extraCondition _ _ _ _ h
  refine ⟨(taskForcesTurns C hc hr m _ _ _ _ (by decide) (by decide)).mpr h,?_⟩
  intro i
  cases i
  · rw [e.2]
    decide
  · rw [e.1]
    decide

end Seeker.Ancestry
