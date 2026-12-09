import ReachLocal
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
namespace Seeker.SourceReach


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

def trySide (s : Bool) : Word Fr gTwo gTwo :=
  .single (.grid _ (.mk (0,0) true site s))
def tryRead : Word Fr gTwo gTwo := .single (.grid _ (.rdPair (0,0) site false))

theorem oneCharge (s : Bool) :
    charge (trySide s) = {Sum.inl (TiedGrid.wayRec true (0,0) site s)} ∧
    charge tryRead = {Sum.inl (pairKey site)} := by
  simp [charge,trySide,tryRead,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE,pairKey]

theorem readIff (C : NNReal) (y : StQ gTwo) :
    InClassQO C gTwo y ⟨gTwo,tryRead⟩ ↔ y.1.1.1 (pairKey site) = true := by
  constructor
  · rintro ⟨⟨_,_,⟨ok,_⟩,_⟩,_⟩
    exact ok
  · intro ok
    refine ⟨⟨_,_,⟨ok,rfl⟩,rfl⟩,?_⟩
    change calibration gTwo (charge tryRead) ≤ C + 2
    rw [(oneCharge true).2]
    simp only [calibration,Finset.card_singleton,Nat.cast_one]
    exact le_trans (by norm_num : (1 : NNReal) ≤ 2) (le_add_of_nonneg_left zero_le)

theorem sideIffQ (C : NNReal) (y : StQ gTwo) (s : Bool) :
    InClassQO C gTwo y ⟨gTwo,trySide s⟩ ↔ openFirstAt site s y.1.1.2 := by
  constructor
  · rintro ⟨⟨_,_,⟨ok,_⟩,_⟩,_⟩
    exact ok
  · intro ok
    refine ⟨⟨_,_,⟨ok,rfl⟩,rfl⟩,?_⟩
    change calibration gTwo (charge (trySide s)) ≤ C + 2
    rw [(oneCharge s).1]
    simp only [calibration,Finset.card_singleton,Nat.cast_one]
    exact le_trans (by norm_num : (1 : NNReal) ≤ 2) (le_add_of_nonneg_left zero_le)

theorem pairOfTests {b : Bool} {y : StQ gTwo} (sym : symmetric b y) (C : NNReal) :
    InClassQO C gTwo y ⟨gTwo,trySide true⟩ ↔ InClassQO C gTwo y ⟨gTwo,trySide false⟩ := by
  rw [sideIffQ,sideIffQ]
  apply exists_congr
  intro q
  exact not_congr (paired sym q)

def soloProfile (x : StQ gTwo) := x.1.1.1 (pairKey site) = false ∧
  (∀ q, (x.1.1.2 site q).1 = nilRow) ∧ ∃ q, (x.1.1.2 site q).2 ≠ nilRow

theorem classGap (V : LinksQ) (b : Bool) (m : Memory) (w : Word Fr gTwo gTwo)
    {y : StQ gTwo} (go : Executes stepQO w (loadAt flat V b m) y)
    (paid : charge w ⊆ keys) {x : StQ gTwo} (single : soloProfile x) (C : NNReal) :
    APFB01.physicalClass (InClassQO C gTwo) y ≠ APFB01.physicalClass (InClassQO C gTwo) x := by
  intro same
  have e : InClassQO C gTwo y = InClassQO C gTwo x :=
    congrArg (Quot.lift (InClassQO C gTwo) (fun _ _ k => k)) same
  have absent : y.1.1.1 (pairKey site) = false := by
    cases v : y.1.1.1 (pairKey site) with
    | false => rfl
    | true =>
      have a := (readIff C y).mpr v
      rw [e,readIff,single.1] at a
      contradiction
  have both := pairOfTests (underBill V b m w go paid absent) C
  rw [e,sideIffQ,sideIffQ] at both
  obtain ⟨q,hq⟩ := both.mpr single.2.2
  exact hq (single.2.1 q)

theorem separateCharge (s : Bool) :
    ¬ charge (trySide s) ⊆ keys := by
  rw [(oneCharge s).1]
  intro sub
  have h := MarkPhase.oneKey _ (sub (Finset.mem_singleton_self _))
  exact Sum.inl_ne_inr h

end Seeker.SourceReach
