import A45History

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

theorem guard45 {g h : Ctx} (f : Fr g h) (x y : StQ g) (mem : memoryEq x y)
    (lx : seed42 (x.1.1.2 site site) ≠ zeroJ) (ly : seed42 (y.1.1.2 site site) ≠ zeroJ)
    (pay : keptFrag gTwo g h f ⊆ keys) : runsQO f x ↔ runsQO f y := by
  rcases x with ⟨⟨⟨bx,X⟩,U,V⟩,mx⟩
  rcases y with ⟨⟨⟨byy,Y⟩,R,S⟩,myy⟩
  change bx = byy ∧ mx = myy at mem
  obtain ⟨rfl,rfl⟩ := mem
  cases f with
  | marks => exact Iff.rfl
  | knockBoth => exact Iff.rfl
  | @grid c d b t =>
    cases t with
    | rd | rdPair | tick1 | tick2 => exact Iff.rfl
    | mk way w s =>
      have token := MarkPhase.oneKey _ (pay (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩))
      exact False.elim (Sum.inl_ne_inr token)
    | mkPair w s =>
      have token := MarkPhase.oneKey _ (pay (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩))
      simp only [pairKey,TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at token
      obtain ⟨rfl,h1,h2,rfl⟩ := token
      have eq : c = (0,0) := Prod.ext h1 h2
      subst c
      exact iff_of_true lx ly

theorem lowerBound45 (m : Memory) (n : ℕ) {h : Ctx} (f : Fr gTwo h)
    (sep : ¬ (runsQO f (finish45 m false n) ↔ runsQO f (finish45 m true n))) :
    4 ≤ calibration gTwo (charge ((Tube038.times (n+1)).append (.single f))) := by
  have outside : ¬ keptFrag gTwo gTwo h f ⊆ keys :=
    fun pay => sep (guard45 f _ _ (mem45 m n) (pairGuard45 m false n) (pairGuard45 m true n) pay)
  rw [charge_append,billT]
  change 4 ≤ calibration gTwo (keys ∪ (keptFrag gTwo gTwo h f ∪ ∅))
  rw [Finset.union_empty]
  have strict : keys ⊂ keys ∪ keptFrag gTwo gTwo h f :=
    ⟨Finset.subset_union_left,fun back => outside (Finset.Subset.trans Finset.subset_union_right back)⟩
  have lt := Finset.card_lt_card strict
  have old : calibration gTwo keys = 3 := ServingMotion.exact_bill site
  unfold calibration at old ⊢
  have three : keys.card = 3 := by exact_mod_cast old
  have four : 4 ≤ (keys ∪ keptFrag gTwo gTwo h f).card := by omega
  exact_mod_cast four

end Seeker.Reuse045
