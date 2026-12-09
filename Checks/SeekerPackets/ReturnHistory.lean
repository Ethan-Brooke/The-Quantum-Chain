import ReturnCycle
import ReturnMarks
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



theorem namedLive (m : Memory) : Live (named m) := by
  refine ⟨?_,⟨FirstPairRecord.target site m,rfl⟩,TwoWays.singlet,rfl,rfl,by decide⟩
  change decide (pairKey site = pairKey site) = true
  exact decide_eq_true rfl

theorem finishLive (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (j : TwoWays.Joint2) (h : completes C hr m j) : Live (endState m j) :=
  kept (beforeWrite m j) ((fullCriterion C hc hr m j).mp h)

theorem stillSeparated (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i : Bool) (n : ℕ) :
    let a := endState m (calibrated i)
    let b := endState m (control i)
    InClass C gTwo a ⟨gTwo,rounds (n+1)⟩ ∧ InClass C gTwo b ⟨gTwo,rounds (n+1)⟩ ∧
    satisfies C hr (after (n+1) a) ∧ satisfies C hr (after (n+1) b) ∧
    sameClass C m (after (n+1) a) ∧ ¬ sameClass C m (after (n+1) b) := by
  obtain ⟨a,b,_,_⟩ := separation C hc hr m i
  have l := finishLive C hc hr _ _ a
  have r := finishLive C hc hr _ _ b
  obtain ⟨goA,tA,_⟩ := everyRound C hc hr _ l n
  obtain ⟨goB,tB,_⟩ := everyRound C hc hr _ r n
  refine ⟨goA,goB,tA,tB,?_⟩
  change (cls C _ = cls C (named m)) ∧ ¬ (cls C _ = cls C (named m))
  rw [(repeated C hc hr _ l (n+1)).2.1,(repeated C hc hr _ r (n+1)).2.1]
  exact sortedFinishes C hc hr m i

theorem retainedIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m u : Memory) (i j : Bool) (n r : ℕ) :
    cls C (after n (endState m (calibrated i))) = cls C (after r (endState u (calibrated j))) ↔
      ∀ t : ServiceMemory.Inside, LawsOfForm.value (m.2 t) = LawsOfForm.value (u.2 t) := by
  have a := finishLive C hc hr m _ (separation C hc hr m i).1
  have b := finishLive C hc hr u _ (separation C hc hr u j).1
  have e : cls C (endState m (calibrated i)) = cls C (named m) :=
    (sortedFinishes C hc hr m i).1
  have f : cls C (endState u (calibrated j)) = cls C (named u) :=
    (sortedFinishes C hc hr u j).1
  rw [(repeated C hc hr _ a n).2.1,(repeated C hc hr _ b r).2.1,e,f]
  exact ServiceMemory.same_after_service_iff C (FirstPairRecord.target site m)
    (FirstPairRecord.target site u) rfl

theorem noCommonDetector (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (n r : ℕ) (w : WordFrom Fr gTwo) :
    InClass C gTwo (after n (endState m (calibrated true))) w ↔
    InClass C gTwo (after r (endState m (calibrated false))) w := by
  have e := (retainedIff C hc hr m m true false n r).mpr (fun _ => rfl)
  exact iff_of_eq (congrFun ((classIff C _ _).mp e) w)

theorem initialService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (flip : Bool) :
    Executes step (writeServe site) (FirstPairRecord.start site flip m) (named m) ∧
    satisfies C hr (named m) ∧ charge (writeServe site) = resource gTwo protocol.val := by
  obtain ⟨_,_,_,_,_,_,_,go,_,all,cost,_⟩ :=
    FirstPairRecord.first_writer_full_service C hc hr site flip m
  exact ⟨go,all,cost.trans bill.symm⟩

end Seeker.Return
