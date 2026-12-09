import CouplingPlate
import CouplingCommon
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
open Seeker.FieldGate
open Seeker.Dispatch
open Seeker.Order
open Seeker.Interference
open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.MarkPhase
namespace Seeker.Coupling


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open APFOne.RelativeRecombination (shifted secondKnock original_second_knock_executes)


open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

def before (b a : Bool) (m : Memory) := cutQ (plate b) (start site a m)
def written (m : Memory) := CornerScalar.state strength (target site m)
def finishQ (m : Memory) := ServingMotion.finish (written m)

theorem cutResult (a : Bool) (m : Memory) :
    act (writer site) (before a a m) = written m := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change Function.update (fun _ => false) (pairKey site) true =
      (fun r => decide (r = pairKey site))
    funext r
    by_cases e : r = pairKey site
    · subst r; simp
    · simp [e]
  · change onlyAtJ site site (gainPair false ((cutQ (plate a) (start site a m)).1.2 site site)) =
      CornerScalar.field strength (onlyAtJ site site TwoWays.singlet)
    rw [retained,if_pos rfl,CornerScalar.localized]

theorem fullServer (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a : Bool) (m : Memory) :
    WriterBoundary.ServesAt C hr (before a a m) (written m) ∧
    satisfies C hr (finishQ m) ∧
    cls C (finishQ m) = cls C (ServingMotion.finish (target site m)) := by
  have h := (FullLinkedService.service_iff C hc hr (before a a m)).mpr
    ((opens a a m).mpr rfl)
  rw [cutResult] at h
  exact ⟨h,h.2.2.2.2.2.1,CornerScalar.physical C strength (by decide) (g := gTwo) (ServingMotion.finish (target site m))⟩

theorem liftedServer (a : Bool) (m : Memory) :
    stepQO gTwo gTwo (writer site) (put (plate a) (before a a m)) (put (plate a) (written m)) ∧
    Executes stepQO (pKeepTwo site).val.2 (put (plate a) (written m)) (put (plate a) (finishQ m)) := by
  constructor
  · refine ⟨(opens a a m).mpr rfl,?_⟩
    exact congrArg (put (plate a)) (cutResult a m).symm
  · have paid : (written m).1.1 (pairKey site) = true := by
      change decide (pairKey site = pairKey site) = true
      exact decide_eq_true rfl
    exact ⟨_,⟨paid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem execute (a : Bool) (m : Memory) :
    Executes stepQO trial (put (plate a) (start site a m)) (put (plate a) (finishQ m)) := by
  obtain ⟨w,s⟩ := liftedServer a m
  exact (executes_append stepQO _ _ _ _).mpr ⟨_,motionRun _ _,_,w,s⟩

theorem selected (C : NNReal) (hc : 1 ≤ C) (b a : Bool) (m : Memory) :
    InClassQO C gTwo (put (plate b) (start site a m)) ⟨gTwo,trial⟩ ↔ b = a := by
  constructor
  · rintro ⟨⟨y,go⟩,_⟩
    obtain ⟨z,pre,_,⟨guard,_⟩,_⟩ :=
      (executes_append stepQO motion (writeServe site) _ _).mp go
    have e := uniqueQ _ pre (motionRun _ _)
    subst z
    exact (opens b a m).mp guard
  · rintro rfl
    refine ⟨⟨_,execute _ _⟩,?_⟩
    change calibration gTwo (charge trial) ≤ _
    rw [cost.2.1]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.Coupling
