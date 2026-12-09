import D48Whole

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
namespace Seeker.Pull048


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045 Seeker.Lift046 Seeker.Filter047

/-- Continuations with the actual earlier addresses still on the ledger. -/
def paid48 (C : NNReal) (L : Finset (Rec gTwo)) (x : StQ gTwo) (v : WordFrom Fr gTwo) :=
  (∃ z, Executes stepQO v.2 x z) ∧ calibration gTwo (L ∪ charge v.2) ≤ cap C gTwo

theorem fresh48 (C : NNReal) : paid48 C ∅ = InClassQO C gTwo := by
  funext x v
  unfold paid48
  rw [Finset.empty_union]
  rfl

theorem after48 (C : NNReal) (L : Finset (Rec gTwo)) {x y : StQ gTwo}
    (w : Word Fr gTwo gTwo) (run : Executes stepQO w x y) (v : WordFrom Fr gTwo) :
    paid48 C (L ∪ charge w) y v ↔ paid48 C L x ⟨v.1,w.append v.2⟩ := by
  unfold paid48
  dsimp only
  rw [charge_append,Finset.union_assoc]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨z,t⟩
    exact ⟨z,(executes_append stepQO w v.2 _ _).mpr ⟨_,run,t⟩⟩
  · rintro ⟨z,t⟩
    obtain ⟨a,b,c⟩ := (executes_append stepQO w v.2 _ _).mp t
    obtain rfl := uniqueQ _ b run
    exact ⟨z,c⟩

theorem carry48 (C : NNReal) (L : Finset (Rec gTwo)) {x y x' y' : StQ gTwo}
    (w : Word Fr gTwo gTwo) (a : Executes stepQO w x x') (b : Executes stepQO w y y')
    (same : APFB01.physicalClass (paid48 C L) x = APFB01.physicalClass (paid48 C L) y) :
    APFB01.physicalClass (paid48 C (L ∪ charge w)) x' =
      APFB01.physicalClass (paid48 C (L ∪ charge w)) y' := by
  have e : paid48 C L x = paid48 C L y :=
    congrArg (Quot.lift (paid48 C L) (fun _ _ k => k)) same
  apply Quot.sound
  change paid48 C (L ∪ charge w) x' = paid48 C (L ∪ charge w) y'
  funext v
  exact propext ((after48 C L w a v).trans ((congrFun e _).to_iff.trans (after48 C L w b v).symm))

theorem motion48 (C : NNReal) (U : LinksQ) (s t : Room)
    (same : APFB01.physicalClass (InClassQO C gTwo) (seat U s) =
      APFB01.physicalClass (InClassQO C gTwo) (seat U t)) :
    APFB01.physicalClass (InClassQO C gTwo) (seat U (cutQ T s)) =
      APFB01.physicalClass (InClassQO C gTwo) (seat U (cutQ T t)) := by
  have go (z : Room) : Executes stepQO Coupling.motion (seat U z) (seat U (cutQ T z)) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
     _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  rw [← fresh48] at same
  have e := carry48 C ∅ _ (go s) (go t) same
  rw [Coupling.cost.1,Finset.empty_union,fresh48] at e
  exact e

theorem finish48 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (U : LinksQ) (s t : Room) (a : proj T s ≠ zeroJ) (b : proj T t ≠ zeroJ)
    (same : APFB01.physicalClass (InClassQO C gTwo) (seat U s) =
      APFB01.physicalClass (InClassQO C gTwo) (seat U t)) :
    serveT C hr hq U s ∧ serveT C hr hq U t ∧
    charge Coupling.trial = keys ∧ calibration gTwo (charge Coupling.trial) = 3 ∧
    APFB01.physicalClass (paid48 C keys) (seat U (finishAt T s)) =
      APFB01.physicalClass (paid48 C keys) (seat U (finishAt T t)) := by
  have x := original C hc hr hq U s a
  have y := original C hc hr hq U t b
  rw [← fresh48] at same
  have e := carry48 C ∅ _ x.1 y.1 same
  rw [Finset.empty_union,Coupling.cost.2.1] at e
  exact ⟨x,y,Coupling.cost.2.1,Coupling.cost.2.2,e⟩

theorem noReset48 (m : Memory) (n : ℕ) :
    InClassQO 1 gTwo (finish45 m true n) ⟨gTwo,check45⟩ ∧
    ¬ paid48 1 keys (finish45 m true n) ⟨gTwo,check45⟩ := by
  refine ⟨(use45 _ _ _ _).mpr rfl,?_⟩
  have hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 le_rfl
  have hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow 1 le_rfl
  have go : Executes stepQO (Tube038.times (n+1)) (loadAt T T true m) (finish45 m true n) :=
    (every 1 le_rfl hr hq T m true (n+1)).1
  have eq := after48 1 ∅ _ go ⟨gTwo,check45⟩
  rw [Finset.empty_union,billT,fresh48] at eq
  intro h
  have impossible := ((append45 1 le_rfl m true n).mp (eq.mp h)).2
  norm_num at impossible

end Seeker.Pull048
