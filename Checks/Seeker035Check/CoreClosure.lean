import CoreAlgebra
import CoreEffects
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
open Seeker.Cost
open Seeker.LinkedScale
namespace Seeker.CoreTest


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

open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)

set_option maxHeartbeats 2400000
set_option maxRecDepth 64000

open Seeker.CommonFlight

open Seeker.SourceReach

open APFBridge
theorem prefixTables :
    effOf relayLink site e0 = t0 ∧ effOf relayLink site eY = t1 ∧ effOf relayLink site eP = t6 := by
  have a : APFBridge.ticks zeroTicks.1 = 0 := rfl
  have b : APFBridge.ticks firstY.1 = 1 := rfl
  have c : APFBridge.ticks six.1 = 6 := rfl
  refine ⟨?_,?_,?_⟩
  · apply Matrix.ext
    intro i j
    unfold e0
    rw [effectEntry,a,rawRows.1]
    fin_cases i <;> fin_cases j <;> norm_num [t0]
  · apply Matrix.ext
    intro i j
    unfold eY
    rw [effectEntry,b,rawRows.2.1]
    fin_cases i <;> fin_cases j <;> norm_num [t1,Complex.ext_iff]
  · apply Matrix.ext
    intro i j
    unfold eP
    rw [effectEntry,c,rawRows.2.2]
    fin_cases i <;> fin_cases j <;> norm_num [t6,Complex.ext_iff]

/-- An explicit polynomial in three actual prefix effects. -/
theorem prefixIdentity :
    ((2 : ℝ) • effOf relayLink site eY - 1) *
    ((8 : ℝ) • effOf relayLink site eP - 1) *
    ((2 : ℝ) • effOf relayLink site e0 - 1) = Complex.I • (1 : Table2) := by
  rw [prefixTables.1,prefixTables.2.1,prefixTables.2.2,multiplyThree]

theorem generatedClosure :
    ∀ M ∈ Algebra.adjoin ℝ (Set.range (effOf relayLink site)),
      Complex.I • M ∈ Algebra.adjoin ℝ (Set.range (effOf relayLink site)) := by
  apply generateI
  · rw [← prefixTables.1]; exact Algebra.subset_adjoin ⟨e0,rfl⟩
  · rw [← prefixTables.2.1]; exact Algebra.subset_adjoin ⟨eY,rfl⟩
  · rw [← prefixTables.2.2]; exact Algebra.subset_adjoin ⟨eP,rfl⟩

/-- The same specified test has a positive weight exactly when the
    unchanged service can be used again, on these two backgrounds. -/
theorem sameTrials (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (b : Bool) (m : Memory) :
    (∀ L, L = relayLink ∨ L = flat →
      (0 < readP L b ↔ InClassQO C gTwo (loadAt flat L b m) ⟨gTwo,twice⟩)) ∧
    (∀ L, L = relayLink ∨ L = flat →
      ∃ z, Executes stepQO Coupling.trial (loadAt flat L b m) z ∧
        met C hr hq z ∧ readP L b = TurnRule3.weight (z.1.1.2 site site).2) ∧
    charge Coupling.trial = keys ∧ charge twice = keys ∧ calibration gTwo (charge twice) = 3 := by
  refine ⟨?_,?_,Coupling.cost.2.1,priceTwice⟩
  · rintro L (rfl|rfl)
    · rw [singleBill C hc b m]
      cases b
      · rw [scores.1]; decide
      · rw [scores.2.1]; decide
    · exact iff_of_true (by cases b <;> simp [scores.2.2.1,scores.2.2.2])
        (flatContinues C hc hr hq b m).1
  · rintro L (rfl|rfl)
    · obtain ⟨go,_,_,done⟩ := Downstream.works C hc hr hq _ (firstLive b m)
      exact ⟨_,go,done,(actualRead b m).1⟩
    · obtain ⟨go,_,_,done,_⟩ := flatService C hc hr b m
      exact ⟨_,go,resultTransfer C hr hq _ done,(actualRead b m).2⟩

end Seeker.CoreTest
