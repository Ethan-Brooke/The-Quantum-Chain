import X42Restore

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

def serviced42 (C : NNReal) (hr : Respects C) (hq : RespectsQ C) (x y : Room) : Prop :=
  ∃ (u : Word Fr gTwo gTwo) (s t : Room),
    charge (u.append (writeServe site)) = keys ∧
    calibration gTwo (charge (u.append (writeServe site))) = 3 ∧
    Executes stepQO u (seat T x) (seat T s) ∧ Executes stepQO u (seat T y) (seat T t) ∧
    WriterBoundary.ServesAt C hr s (act (writer site) s) ∧
    ¬ WriterBoundary.ServesAt C hr t (act (writer site) t) ∧
    met C hr hq (seat T (keep42 s)) ∧
    InClassQO C gTwo (seat T x) ⟨gTwo,u.append (writeServe site)⟩ ∧
    ¬ InClassQO C gTwo (seat T y) ⟨gTwo,u.append (writeServe site)⟩

theorem sufficient42 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (x y : Room) {A B : Joint2}
    (a : x.1.2 = onlyAtJ site site A) (b : y.1.2 = onlyAtJ site site B)
    (split : break42 A B) : serviced42 C hr hq x y := by
  obtain ⟨j,l,i,k,ch,hi,hk,on,off⟩ := split
  obtain ⟨w,s,t,bill,r,u,f,g⟩ := restore42 C hc hr hq ch x y a b
  obtain ⟨v,free,fly⟩ := home42 i k hi hk
  let p := landed42 s i k j
  let q := landed42 t i k l
  let z := w.append v
  have first : Executes stepQO z (seat T x) (seat T p) :=
    (executes_append stepQO w v _ _).mpr ⟨_,r,fly s j (occupied42 ch).1 f⟩
  have second : Executes stepQO z (seat T y) (seat T q) :=
    (executes_append stepQO w v _ _).mpr ⟨_,u,fly t l (occupied42 ch).2 g⟩
  have price : charge (z.append (writeServe site)) = keys := by
    have cost : charge (writeServe site) = keys := bill_at_every_phase 0 site
    unfold z
    rw [charge_append,charge_append,free,Finset.union_empty,cost,Finset.union_eq_right.mpr bill]
  obtain ⟨run,srv,res⟩ := write42 C hc hr hq p on
  refine ⟨z,p,q,price,?_,first,second,srv,?_,res,⟨⟨seat T (keep42 p),?_⟩,?_⟩,?_⟩
  · rw [price]; exact ServingMotion.exact_bill site
  · exact fun h => (FullLinkedService.service_iff C hc hr q).mp h off
  · exact (executes_append stepQO z _ _ _).mpr ⟨_,first,run⟩
  · change calibration gTwo (charge (z.append (writeServe site))) ≤ _
    rw [price]; exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rintro ⟨⟨d,go⟩,_⟩
    obtain ⟨m,prior,tail⟩ := (executes_append stepQO z (writeServe site) _ _).mp go
    have e := uniqueQ z prior second
    subst m
    obtain ⟨_,⟨ok,_⟩,_⟩ := tail
    exact ok off

theorem criterion42 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (x y : Room) {A B : Joint2} (m : memoryEq (seat T x) (seat T y))
    (a : x.1.2 = onlyAtJ site site A) (b : y.1.2 = onlyAtJ site site B)
    (la : live42 A) (lb : live42 B) :
    (separates42 C (seat T x) (seat T y) ↔ break42 A B) ∧
    (break42 A B ↔ serviced42 C hr hq x y) := by
  have n := necessary42 C (seat T x) (seat T y) m rfl rfl a b la lb
  have s := sufficient42 C hc hr hq x y a b
  have pay : serviced42 C hr hq x y → separates42 C (seat T x) (seat T y) := by
    rintro ⟨u,_,_,cost,_,_,_,_,_,_,yes,no⟩
    exact ⟨gTwo,u.append (writeServe site),by rw [cost],yes,no⟩
  exact ⟨⟨n,pay ∘ s⟩,⟨s,n ∘ pay⟩⟩

end Seeker.Kernel042
