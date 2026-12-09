import ReuseLoop
import Definitions.Def_APFB07a_ProtocolBinding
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
open Seeker.Coupling
open Seeker.Derivation
open Seeker.Downstream APFClosedWorld.Occupant
open Seeker.RowBridge
open Seeker.FieldNetwork
open Seeker.Arrival
open Seeker.Reuse
namespace Seeker.Cost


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

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

noncomputable def bill (w : Pr gTwo) : ℝ :=
  APFB07a.protocolBill (fun p : Pr gTwo => resource gTwo p.val) (calibration gTwo) w

def eligible (C : NNReal) (hr : Respects C) (hq : RespectsQ C) (w : Pr gTwo) : Prop :=
  APFB07a.protocolAdmissible (fun p : Pr gTwo => resource gTwo p.val) (calibration gTwo)
    (maint gTwo) (fun p s t => suff gTwo p s (renameQ gTwo (qt C hq t)))
    (fun p t s => usesActual gTwo p (renameQ gTwo (qt C hq t)) s)
    (cap C gTwo : ℝ) (family C hr hq) w

def cheapest (C : NNReal) (hr : Respects C) (hq : RespectsQ C) (w : Pr gTwo) : Prop :=
  eligible C hr hq w ∧ ∀ r, eligible C hr hq r → bill w ≤ bill r

theorem atKeys {w : Pr gTwo} (e : resource gTwo w.val = keys) : bill w = 3 := by
  change (calibration gTwo (resource gTwo w.val) : ℝ) = 3
  rw [e,show calibration gTwo keys = 3 from ServingMotion.exact_bill site]
  norm_num

theorem qualified (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (w : Pr gTwo) (e : resource gTwo w.val = keys) : eligible C hr hq w := by
  constructor
  · exact (transportJoint C hr hq _ w).mpr
      ((SignRequirement.all_families C hr w e _).mpr (Finset.Subset.refl _))
  · change bill w ≤ (cap C gTwo : ℝ)
    change (calibration gTwo (resource gTwo w.val) : ℝ) ≤ _
    rw [e]
    exact_mod_cast (show calibration gTwo keys ≤ cap C gTwo from
      (ServingMotion.admitted_from_start C hc site Finset.univ).2)

theorem tight (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    (w : Pr gTwo) (hw : eligible C hr hq w) (le : bill w ≤ 3) :
    resource gTwo w.val = keys := by
  have full : w ∈ qJoint C hq (family C hr hq) := hw.1
  apply SignRequirement.full_bill_fixes_records C hr w ((transportJoint C hr hq _ w).mp full)
  change (calibration gTwo (resource gTwo w.val) : ℝ) ≤ 3 at le
  exact_mod_cast le

theorem keyMin (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (w : Pr gTwo) : cheapest C hr hq w ↔ resource gTwo w.val = keys := by
  have e : resource gTwo sameWord.val = keys := Coupling.cost.2.1
  constructor
  · rintro ⟨hw,lo⟩
    exact tight C hr hq w hw ((lo _ (qualified C hc hr hq sameWord e)).trans_eq (atKeys e))
  · intro eq
    refine ⟨qualified C hc hr hq w eq,fun r hr' => ?_⟩
    rw [atKeys eq]
    exact le_of_not_gt (fun lt => lt.ne (atKeys (tight C hr hq r hr' lt.le)))

theorem bothMinimum (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C) :
    cheapest C hr hq sameWord ∧ cheapest C hr hq laterWord :=
  ⟨(keyMin C hc hr hq _).mpr Coupling.cost.2.1,(keyMin C hc hr hq _).mpr laterKeys⟩

theorem suffixBill (n : ℕ) {g} (w : Word Fr gTwo g) :
    charge ((schedule n false).append w) = charge ((schedule n true).append w) := by
  rw [charge_append,charge_append,scheduleCost,scheduleCost]

end Seeker.Cost
