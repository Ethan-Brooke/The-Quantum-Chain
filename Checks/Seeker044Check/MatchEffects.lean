import MatchBase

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
namespace Seeker.ClosureTest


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

set_option maxHeartbeats 8200000
set_option maxRecDepth 64000

open Seeker.CommonFlight

open Seeker.SourceReach

open APFBridge
open APFOne.FirstPairRecord (rawJoint)
open PairedRead (roomOf kept observe)
open Seeker.CoreTest


theorem altEntry (m : Meas) (o : Out site m) (i j : Fin 2) :
    effOf alt site ⟨m,{o}⟩ i j =
      ((1 / (2 : ℝ)^APFBridge.ticks m.1 : ℝ) : ℂ) *
        (star (APFBridge.row alt m.1 site o.1.1 o.2 i) *
          APFBridge.row alt m.1 site o.1.1 o.2 j) := by
  simp [effOf,outer]

theorem sameHome :
    APFBridge.row alt six.1 site outP.1.1 outP.2 =
      APFBridge.row relayLink six.1 site outP.1.1 outP.2 := by
  have a : APFBridge.row alt six.1 site outP.1.1 outP.2 =
      ![cpart true ⟨-2,-2,2,0⟩,cpart true ⟨-2,-2,-2,0⟩] := rfl
  rw [a,rawRows.2.2]
  norm_num [cpart,Complex.ext_iff,funext_iff,Fin.forall_fin_two]

theorem sameThree :
    effOf alt site e0 = effOf relayLink site e0 ∧
    effOf alt site eY = effOf relayLink site eY ∧
    effOf alt site eP = effOf relayLink site eP := by
  have r : APFBridge.row alt firstY.1 site out1.1.1 out1.2 =
      ![cpart true ⟨0,-1,0,0⟩,cpart true ⟨1,0,0,0⟩] := rfl
  have b : APFBridge.ticks firstY.1 = 1 := rfl
  refine ⟨?_,?_,?_⟩
  · apply Matrix.ext
    intro i j
    unfold e0
    rw [altEntry,effectEntry]
    rfl
  · rw [prefixTables.2.1]
    apply Matrix.ext
    intro i j
    unfold eY
    rw [altEntry,b,r]
    fin_cases i <;> fin_cases j <;> norm_num [t1,cpart,Complex.ext_iff]
  · apply Matrix.ext
    intro i j
    unfold eP
    rw [altEntry,effectEntry,sameHome]

theorem sameIdentity :
    ((2 : ℝ) • effOf alt site eY - 1) * ((8 : ℝ) • effOf alt site eP - 1) *
      ((2 : ℝ) • effOf alt site e0 - 1) = Complex.I • (1 : Table2) := by
  rw [sameThree.1,sameThree.2.1,sameThree.2.2,prefixIdentity]

theorem closureAlt :
    ∀ M ∈ Algebra.adjoin ℝ (Set.range (effOf alt site)),
      Complex.I • M ∈ Algebra.adjoin ℝ (Set.range (effOf alt site)) := by
  apply generateI
  · rw [← prefixTables.1,← sameThree.1]; exact Algebra.subset_adjoin ⟨e0,rfl⟩
  · rw [← prefixTables.2.1,← sameThree.2.1]; exact Algebra.subset_adjoin ⟨eY,rfl⟩
  · rw [← prefixTables.2.2,← sameThree.2.2]; exact Algebra.subset_adjoin ⟨eP,rfl⟩

end Seeker.ClosureTest
