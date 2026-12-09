import MatchEffects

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


def unit01 : Table2 := Matrix.of ![![0,1],![0,0]]
def unit10 : Table2 := Matrix.of ![![0,0],![1,0]]

theorem spanAll (A : Subalgebra ℝ Table2) (h0 : t0 ∈ A) (h1 : t1 ∈ A) (h6 : t6 ∈ A) :
    A = ⊤ := by
  have hI := generateI A h0 h1 h6
  have h11 := A.sub_mem A.one_mem h0
  have c01 : unit01 = t0 * ((8 : ℝ) • t6 - 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [unit01,t0,t6,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.real_smul]
  have c10 : unit10 = ((8 : ℝ) • t6 - 1) * t0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [unit10,t0,t6,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.real_smul]
  have hx := A.sub_mem (A.smul_mem h6 (8 : ℝ)) A.one_mem
  have h01 : unit01 ∈ A := c01.symm ▸ A.mul_mem h0 hx
  have h10 : unit10 ∈ A := c10.symm ▸ A.mul_mem hx h0
  have scale (a : ℂ) {M : Table2} (h : M ∈ A) : a • M ∈ A := by
    have e : a • M = a.re • M + a.im • (Complex.I • M) := by
      conv => lhs; rw [← Complex.re_add_im a,add_smul,mul_smul]
      simp only [Complex.coe_smul]
    rw [e]
    exact A.add_mem (A.smul_mem h _) (A.smul_mem (hI _ h) _)
  apply top_unique
  intro M _
  have e : M = (M 0 0) • t0 + (M 0 1) • unit01 + (M 1 0) • unit10 + (M 1 1) • (1-t0) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [t0,unit01,unit10]
  rw [e]
  exact A.add_mem (A.add_mem (A.add_mem (scale _ h0) (scale _ h01)) (scale _ h10)) (scale _ h11)

theorem sameFullAlgebra :
    Algebra.adjoin ℝ (Set.range (effOf alt site)) = ⊤ ∧
    Algebra.adjoin ℝ (Set.range (effOf relayLink site)) = ⊤ := by
  constructor
  · apply spanAll
    · rw [← prefixTables.1,← sameThree.1]; exact Algebra.subset_adjoin ⟨e0,rfl⟩
    · rw [← prefixTables.2.1,← sameThree.2.1]; exact Algebra.subset_adjoin ⟨eY,rfl⟩
    · rw [← prefixTables.2.2,← sameThree.2.2]; exact Algebra.subset_adjoin ⟨eP,rfl⟩
  · apply spanAll
    · rw [← prefixTables.1]; exact Algebra.subset_adjoin ⟨e0,rfl⟩
    · rw [← prefixTables.2.1]; exact Algebra.subset_adjoin ⟨eY,rfl⟩
    · rw [← prefixTables.2.2]; exact Algebra.subset_adjoin ⟨eP,rfl⟩

end Seeker.ClosureTest
