import MatchChannel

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

theorem vanished (x y : ℤ) :
    FieldNetwork.opposed x y 0 0 = zeroJ ↔ TurnRule3.weight (FieldNetwork.opposed x y 0 0).1 = 0 := by
  have z : x^2 + y^2 = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro h
      constructor
      · by_contra t
        nlinarith [sq_pos_of_ne_zero t,sq_nonneg y]
      · by_contra t
        nlinarith [sq_pos_of_ne_zero t,sq_nonneg x]
    · rintro ⟨rfl,rfl⟩
      norm_num
  simp [FieldNetwork.opposed,Prod.ext_iff,zeroJ,TurnRule3.weight,z]

theorem active (L : LinksQ) (s : Room) (a b : ℤ) (nz : a ≠ 0 ∨ b ≠ 0)
    (e : s.1.2 = FieldNetwork.launch a b 0 0) :
    proj L s ≠ zeroJ ↔ port L ≠ 0 := by
  have n : a^2 + b^2 ≠ 0 := by
    rcases nz with ha|hb
    · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b))
    · exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb))
  have bridge : proj L s = zeroJ ↔ TurnRule3.weight (proj L s).1 = 0 := by
    rw [response L s a b e]
    exact vanished _ _
  rw [ne_eq,bridge,responseNorm L s a b e,mul_eq_zero,or_iff_right n]

theorem bIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C) (L : LinksQ) (m : Memory)
    (e : proj L (start site true m) = initialPair true) :
    InClassQO C gTwo (loadAt flat L true m) ⟨gTwo,twice⟩ ↔ port L ≠ 0 := by
  have h : proj L (start site true m) ≠ zeroJ := by rw [e]; decide
  have u : (finishAt L (start site true m)).1.2 = FieldNetwork.launch (-4) 0 0 0 := by
    rw [(finishData _ _).1,e]
    rfl
  exact (secondTest C hc hr hq L _ h).trans (active L _ (-4) 0 (by decide) u)

theorem ports : port relayLink = 0 ∧ port alt = 4 := ⟨rfl,rfl⟩

theorem portEntry (L : LinksQ) :
    effOf L site oppEffect 1 1 = (port L : ℂ) / 64 := by
  have entry : effOf L site oppEffect 1 1 =
      ((1 / (2 : ℝ)^APFBridge.ticks six.1 : ℝ) : ℂ) *
        (star (APFBridge.row L six.1 site oppOut.1.1 oppOut.2 1) *
          APFBridge.row L six.1 site oppOut.1.1 oppOut.2 1) := by
    simp [oppEffect,effOf,outer]
  have r : APFBridge.row L six.1 site oppOut.1.1 oppOut.2 1 = cpart false (atHome L APFBridge.e2) := rfl
  have v : APFBridge.ticks six.1 = 6 := rfl
  rw [entry,r,v,portNorm]
  apply Complex.ext <;> norm_num [cpart,pow_two] <;> ring

theorem nextByEntry (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (L : LinksQ) (m : Memory) (e : proj L (start site true m) = initialPair true) :
    InClassQO C gTwo (loadAt flat L true m) ⟨gTwo,twice⟩ ↔ effOf L site oppEffect 1 1 ≠ 0 := by
  rw [bIff C hc hr hq L m e,portEntry]
  simp

end Seeker.ClosureTest
