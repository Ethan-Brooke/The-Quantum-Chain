import X42Orbit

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
namespace Seeker.Kernel042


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041

open APFPaper6.TwoWays (Joint2)
def place42 (s : Room) (F : JField) {c : GCtx} : StQ (c,twoModulators) :=
  (((s.1.1,F),T,T),s.2)

def travel42 (i k : ℕ) {c : GCtx} (w : Word Fr gTwo (c,twoModulators)) :=
  charge w = ∅ ∧ ∀ (s : Room) (j : Joint2), live42 j → s.1.2 = onlyAtJ site site j →
    Executes stepQO w (seat T s) (place42 s (motion42 i k j))

theorem flight42 (i k : ℕ) :
    ∃ w : Word Fr gTwo ((axis42 i,axis42 k),twoModulators), travel42 i k w := by
  induction k with
  | zero =>
    induction i with
    | zero =>
      refine ⟨.nil _,rfl,?_⟩
      intro s j live eq
      rw [begins42,live.1,← eq]
      rfl
    | succ i ih =>
      obtain ⟨w,cost,go⟩ := ih
      let t : Fr ((axis42 i,axis42 0),twoModulators) ((axis42 (i+1),axis42 0),twoModulators) :=
        .grid _ (.tick1 _)
      refine ⟨w.append (.single t),?_,?_⟩
      · rw [charge_append,cost,Finset.empty_union]
        simp [t,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf]
      · intro s j live eq
        rw [← one42]
        exact (executes_append stepQO w (.single t) _ _).mpr ⟨_,go s j live eq,_,⟨trivial,rfl⟩,rfl⟩
  | succ k ih =>
    obtain ⟨w,cost,go⟩ := ih
    let t : Fr ((axis42 i,axis42 k),twoModulators) ((axis42 i,axis42 (k+1)),twoModulators) :=
      .grid _ (.tick2 _)
    refine ⟨w.append (.single t),?_,?_⟩
    · rw [charge_append,cost,Finset.empty_union]
      simp [t,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf]
    · intro s j live eq
      rw [← two42]
      exact (executes_append stepQO w (.single t) _ _).mpr ⟨_,go s j live eq,_,⟨trivial,rfl⟩,rfl⟩

theorem home42 (i k : ℕ) (hi : axis42 i = 0) (hk : axis42 k = 0) :
    ∃ w : Word Fr gTwo gTwo, travel42 i k w := by
  have e := flight42 i k
  rw [hi,hk] at e
  exact e

end Seeker.Kernel042
