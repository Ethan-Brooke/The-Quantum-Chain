import X42Flight
import X42Trace
import X42Rank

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

def keep42 (s : Room) := ServingMotion.finish (act (writer site) s)
def landed42 (s : Room) (i k : ℕ) (j : Joint2) : Room :=
  ((s.1.1,motion42 i k j),s.2)

theorem write42 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (s : Room) (yes : seed42 (s.1.2 site site) ≠ zeroJ) :
    Executes stepQO (writeServe site) (seat T s) (seat T (keep42 s)) ∧
    WriterBoundary.ServesAt C hr s (act (writer site) s) ∧
    met C hr hq (seat T (keep42 s)) := by
  have a := (FullLinkedService.service_iff C hc hr s).mpr yes
  have booked : (act (writer site) s).1.1 (pairKey site) = true := by
    change Function.update s.1.1 (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  exact ⟨⟨_,⟨yes,rfl⟩,_,⟨booked,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,
    a,resultTransfer C hr hq _ a.2.2.2.2.2.1⟩

theorem restore42 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    {A B j l : Joint2} (ch : chain42 A B j l) (x y : Room)
    (a : x.1.2 = onlyAtJ site site A) (b : y.1.2 = onlyAtJ site site B) :
    ∃ (w : Word Fr gTwo gTwo) (s t : Room), charge w ⊆ keys ∧
      Executes stepQO w (seat T x) (seat T s) ∧ Executes stepQO w (seat T y) (seat T t) ∧
      s.1.2 = onlyAtJ site site j ∧ t.1.2 = onlyAtJ site site l := by
  induction ch with
  | start _ _ => exact ⟨.nil _,x,y,Finset.empty_subset _,rfl,rfl,a,b⟩
  | @step j l i k h hi hk ja lb ih =>
    obtain ⟨w,s,t,bill,r,u,f,g⟩ := ih
    obtain ⟨v,free,trip⟩ := home42 i k hi hk
    let p := landed42 s i k j
    let q := landed42 t i k l
    have left : Executes stepQO v (seat T s) (seat T p) :=
      trip s j (occupied42 h).1 f
    have right : Executes stepQO v (seat T t) (seat T q) :=
      trip t l (occupied42 h).2 g
    refine ⟨(w.append v).append (writeServe site),keep42 p,keep42 q,?_,?_,?_,rfl,rfl⟩
    · have cost : charge (writeServe site) = keys := bill_at_every_phase 0 site
      rw [charge_append,charge_append,free,Finset.union_empty,cost,Finset.union_eq_right.mpr bill]
    · exact (executes_append stepQO _ _ _ _).mpr
        ⟨_,(executes_append stepQO w v _ _).mpr ⟨_,r,left⟩,(write42 C hc hr hq p ja).1⟩
    · exact (executes_append stepQO _ _ _ _).mpr
        ⟨_,(executes_append stepQO w v _ _).mpr ⟨_,u,right⟩,(write42 C hc hr hq q lb).1⟩

end Seeker.Kernel042
