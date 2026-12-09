import A45Sharp
import A45Result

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
namespace Seeker.Reuse045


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044

def extended45 (C : NNReal) (m : Memory) (n : ℕ) {h : Ctx} (f : Fr gTwo h) (b : Bool) :=
  InClassQO C gTwo (loadAt T T b m) ⟨h,(Tube038.times (n+1)).append (.single f)⟩

theorem oneStep45 (C : NNReal) (hc : 1 ≤ C) (m : Memory) (n : ℕ) {h : Ctx} (f : Fr gTwo h)
    (b : Bool) : extended45 C m n f b ↔ runsQO f (finish45 m b n) ∧
    calibration gTwo (charge ((Tube038.times (n+1)).append (.single f))) ≤ C+2 := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  have go : Executes stepQO (Tube038.times (n+1)) (loadAt T T b m) (finish45 m b n) :=
    (every C hc hr hq T m b (n+1)).1
  constructor
  · rintro ⟨⟨z,run⟩,pay⟩
    obtain ⟨y,r,t⟩ := (executes_append stepQO (Tube038.times (n+1)) (.single f) _ _).mp run
    obtain rfl := uniqueQ _ r go
    obtain ⟨_,⟨ok,_⟩,_⟩ := t
    exact ⟨ok,pay⟩
  · rintro ⟨ok,pay⟩
    exact ⟨⟨_,(executes_append stepQO (Tube038.times (n+1)) (.single f) _ _).mpr
      ⟨_,go,_,⟨ok,rfl⟩,rfl⟩⟩,pay⟩

theorem sharp45 (C : NNReal) (hc : 1 ≤ C) (m : Memory) (n : ℕ) :
    (∃ (h : Ctx) (f : Fr gTwo h), extended45 C m n f true ∧ ¬ extended45 C m n f false)
      ↔ 2 ≤ C := by
  constructor
  · rintro ⟨h,f,yes,no⟩
    obtain ⟨ok,budget⟩ := (oneStep45 C hc m n f true).mp yes
    have four := lowerBound45 m n f (fun e =>
      no ((oneStep45 C hc m n f false).mpr ⟨e.mpr ok,budget⟩))
    exact le_of_add_le_add_right (show (2 : NNReal)+2 ≤ C+2 from
      le_trans (by norm_num : (2 : NNReal)+2 ≤ 4) (four.trans budget))
  · intro c
    refine ⟨gTwo,.grid _ (.mk (0,0) true site true),?_,?_⟩
    · exact (append45 C hc m true n).mpr ⟨rfl,c⟩
    · exact fun run => Bool.false_ne_true ((append45 C hc m false n).mp run).1

end Seeker.Reuse045
