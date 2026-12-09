import PairPhase
import Mathlib.RingTheory.Adjoin.Basic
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

abbrev Table2 := Matrix (Fin 2) (Fin 2) ℂ
noncomputable def t0 : Table2 := Matrix.of ![![1,0],![0,0]]
noncomputable def t1 : Table2 := Matrix.of ![![1/2,Complex.I/2],![-Complex.I/2,1/2]]
noncomputable def t6 : Table2 := Matrix.of ![![1/8,1/8],![1/8,1/8]]

/-- The three prefix effects already suffice over the reals. -/
theorem multiplyThree :
    ((2 : ℝ) • t1 - 1) * ((8 : ℝ) • t6 - 1) * ((2 : ℝ) • t0 - 1) =
      Complex.I • (1 : Table2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [t0,t1,t6,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.real_smul]
  all_goals ring

theorem generateI (A : Subalgebra ℝ Table2) (h0 : t0 ∈ A) (h1 : t1 ∈ A) (h6 : t6 ∈ A) :
    ∀ M ∈ A, Complex.I • M ∈ A := by
  have h : Complex.I • (1 : Table2) ∈ A := by
    rw [← multiplyThree]
    exact A.mul_mem (A.mul_mem (A.sub_mem (A.smul_mem h1 _) A.one_mem)
      (A.sub_mem (A.smul_mem h6 _) A.one_mem)) (A.sub_mem (A.smul_mem h0 _) A.one_mem)
  intro M hM
  simpa only [smul_mul_assoc,one_mul] using A.mul_mem h hM

end Seeker.CoreTest
