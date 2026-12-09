import ReturnBasis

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
namespace Seeker.ReturnForm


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
open Seeker.CoreTest Seeker.ClosureTest

def high (j : TwoWays.Joint2) : Amp := (j.1.y,j.1.z)
def low (j : TwoWays.Joint2) : Amp := (j.2.r,j.2.x)
def pick (L : LinksQ) (m : Memory) (b : Bool) := proj L (start site b m)

theorem highSum (L : LinksQ) (m : Memory) :
    high (pick L m false) + high (pick L m true) =
      ((2*(col2 L).y,2*(col2 L).z) : Amp) := by
  unfold pick
  rw [(firstFormula L m).1,(firstFormula L m).2]
  apply Prod.ext <;> simp [high,FieldNetwork.opposed] <;> ring

theorem bySum (L : LinksQ) (m : Memory) :
    port L = 0 ↔ high (pick L m false) + high (pick L m true) = 0 := by
  rw [highSum,portNorm]
  change (col2 L).y ^ 2 + (col2 L).z ^ 2 = 0 ↔ _
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  constructor
  · intro h
    constructor
    · have t : (col2 L).y = 0 := by
        by_contra n
        nlinarith [sq_pos_of_ne_zero n,sq_nonneg (col2 L).z]
      rw [t,mul_zero]
    · have t : (col2 L).z = 0 := by
        by_contra n
        nlinarith [sq_pos_of_ne_zero n,sq_nonneg (col2 L).y]
      rw [t,mul_zero]
  · rintro ⟨a,b⟩
    have ha : (col2 L).y = 0 := by omega
    have hb : (col2 L).z = 0 := by omega
    rw [ha,hb]
    norm_num

theorem liveUpper (L : LinksQ) (m : Memory) (b : Bool)
    (ok : pick L m b ≠ zeroJ) (z : low (pick L m b) = 0) :
    ∃ a d : ℤ, (a ≠ 0 ∨ d ≠ 0) ∧ pick L m b = FieldNetwork.opposed a d 0 0 := by
  suffices h : ∀ a d c f : ℤ, pick L m b = FieldNetwork.opposed a d c f →
      ∃ a d : ℤ, (a ≠ 0 ∨ d ≠ 0) ∧ pick L m b = FieldNetwork.opposed a d 0 0 by
    cases b
    · exact h _ _ _ _ (firstFormula L m).1
    · exact h _ _ _ _ (firstFormula L m).2
  intro a d c f e
  rw [e] at z
  have hc : c = 0 := congrArg Prod.fst z
  have hf : f = 0 := congrArg Prod.snd z
  subst c
  subst f
  refine ⟨a,d,?_,e⟩
  by_contra! k
  apply ok
  rw [e,k.1,k.2]
  rfl

theorem bBySum (C : NNReal) (hc : 1 ≤ C) (L : LinksQ) (m : Memory)
    (ok : pick L m true ≠ zeroJ) (z : low (pick L m true) = 0) :
    InClassQO C gTwo (loadAt flat L true m) ⟨gTwo,twice⟩ ↔
      high (pick L m false) + high (pick L m true) ≠ 0 := by
  have hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  have hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨a,d,n,e⟩ := liveUpper L m true ok z
  have r := (finishData L (start site true m)).1
  unfold pick at e
  rw [e] at r
  exact (secondTest C hc hr hq L (start site true m) ok).trans
    ((active L _ a d n r).trans (not_congr (bySum L m)))

end Seeker.ReturnForm
