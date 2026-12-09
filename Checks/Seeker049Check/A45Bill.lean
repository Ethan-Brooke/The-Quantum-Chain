import A45Depth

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

theorem paid45 (n : ℕ) :
    charge (probe45 n) = insert (Sum.inl Tube038.newKey) keys ∧
    Sum.inl Tube038.newKey ∉ keys ∧ calibration gTwo (charge (probe45 n)) = 4 := by
  have eq : charge (probe45 n) = charge Tube038.extra := by
    rw [probe45,Tube038.extra,charge_append,charge_append,billT,Coupling.cost.2.1]
    rfl
  rw [eq]
  exact accounting

theorem append45 (C : NNReal) (hc : 1 ≤ C) (m : Memory) (b : Bool) (n : ℕ) :
    InClassQO C gTwo (loadAt T T b m) ⟨gTwo,probe45 n⟩ ↔ b = true ∧ 2 ≤ C := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  have go : Executes stepQO (Tube038.times (n+1)) (loadAt T T b m) (finish45 m b n) :=
    (every C hc hr hq T m b (n+1)).1
  have price : calibration gTwo (charge (probe45 n)) ≤ C+2 ↔ 2 ≤ C := by
    rw [(paid45 n).2.2,show (4 : NNReal) = 2+2 by norm_num]
    exact ⟨fun h => le_of_add_le_add_right h,fun h => add_le_add h le_rfl⟩
  constructor
  · rintro ⟨⟨z,run⟩,budget⟩
    obtain ⟨y,r,t⟩ := (executes_append stepQO (Tube038.times (n+1)) check45 _ _).mp run
    obtain rfl := uniqueQ _ r go
    obtain ⟨_,⟨ok,_⟩,_⟩ := t
    exact ⟨(use45 C m b n).mp ((sideIffQ C _ true).mpr ok),price.mp budget⟩
  · rintro ⟨eq,c⟩
    obtain ⟨⟨y,t⟩,_⟩ := (use45 C m b n).mpr eq
    exact ⟨⟨y,(executes_append stepQO (Tube038.times (n+1)) check45 _ _).mpr
      ⟨_,go,t⟩⟩,price.mpr c⟩

theorem write45 (m : Memory) (n : ℕ) :
    (finish45 m true n).1.1.1 Tube038.newKey = false ∧
    ∃ y, Executes stepQO check45 (finish45 m true n) y ∧
      y.1.1.1 Tube038.newKey = true ∧ y.1.1.1 (pairKey site) = true ∧
      y.2 = (finish45 m true n).2 := by
  have ne : Tube038.newKey ≠ pairKey site := Sum.inl_ne_inr
  have no : ∀ i, (stage m true i).1.1 Tube038.newKey = false := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      change Function.update (stage m true i).1.1 (pairKey site) true Tube038.newKey = false
      rw [Function.update_of_ne ne,ih]
  refine ⟨no _,?_⟩
  have h := (sideIffQ 1 (finish45 m true n) true).mp ((use45 1 m true n).mpr rfl)
  refine ⟨_,⟨_,⟨h,rfl⟩,rfl⟩,?_,?_,rfl⟩
  · change Function.update (finish45 m true n).1.1.1 Tube038.newKey true Tube038.newKey = true
    exact Function.update_self ..
  · change Function.update (finish45 m true n).1.1.1 Tube038.newKey true (pairKey site) = true
    rw [Function.update_of_ne (Ne.symm ne)]
    exact (finishData T (stage m true n)).2

end Seeker.Reuse045
