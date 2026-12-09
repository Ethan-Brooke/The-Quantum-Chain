import CouplingGauge
import CouplingControl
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

theorem bare (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (L : LinksQ) (a : Bool) (m : Memory) :
    Executes stepQO (writeServe site) (put L (start site a m))
      (put L (ServingMotion.finish (target site m))) ∧
    WriterBoundary.ServesAt C hr (start site a m) (target site m) ∧
    charge (writeServe site) = keys := by
  obtain ⟨_,paid,⟨enabled,eq⟩,_⟩ := FirstPairRecord.first_writer_full_service C hc hr site a m
  have srv := (FullLinkedService.service_iff C hc hr (start site a m)).mpr enabled
  rw [← eq] at srv
  have first : stepQO gTwo gTwo (writer site) (put L (start site a m)) (put L (target site m)) :=
    ⟨enabled,congrArg (put L) eq⟩
  exact ⟨⟨_,first,_,⟨paid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,srv,bill_at_every_phase 0 site⟩

theorem selectAndServe (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (m : Memory) :
    OddLoop (plate b) ∧
    (∀ a, Executes stepQO motion (put (plate b) (start site a m)) (put (plate b) (before b a m)) ∧
      (before b a m).1.1 (pairKey site) = false ∧
      (runsQO (writer site) (put (plate b) (before b a m)) ↔ b = a) ∧
      (InClassQO C gTwo (put (plate b) (start site a m)) ⟨gTwo,trial⟩ ↔ b = a)) ∧
    Executes stepQO trial (put (plate b) (start site b m)) (put (plate b) (finishQ m)) ∧
    (written m).1.1 (pairKey site) = true ∧
    WriterBoundary.ServesAt C hr (before b b m) (written m) ∧
    satisfies C hr (finishQ m) ∧
    cls C (finishQ m) = cls C (ServingMotion.finish (target site m)) ∧
    charge trial = keys ∧ calibration gTwo (charge trial) = 3 := by
  obtain ⟨s,t,c⟩ := fullServer C hc hr b m
  have paid : (target site m).1.1 (pairKey site) = true :=
    (FirstPairRecord.first_writer_full_service C hc hr site b m).2.1
  exact ⟨plateOdd b,fun a => ⟨motionRun _ _,rfl,opens b a m,selected C hc b a m⟩,
    execute b m,paid,s,t,c,cost.2⟩

theorem noSettingChange (w : Word Fr gTwo gTwo) (s t : Room) (b : Bool) :
    ¬ Executes stepQO w (put (plate b) s) (put (plate (!b)) t) := by
  intro run
  have e : plate (!b) = plate b := congrArg Prod.snd (fixedQuarterLinks w run)
  have k := congrFun (congrFun e 0) ⟨0,1,1⟩
  cases b <;> revert k <;> decide

end Seeker.Coupling
