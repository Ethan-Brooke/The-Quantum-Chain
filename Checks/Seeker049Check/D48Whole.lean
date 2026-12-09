import D48Filter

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

open APFPaper6.TwoWays (Joint2)

theorem shortSlots48 (m : Memory) (c : Bool) (n u v : ℕ)
    (hu : 6 ∣ u) (hv : 6 ∣ v) (a : u ≤ 1866) (b : v ≤ 1866)
    (h : live42 (returned m c n)) :
    generated48 (back42 u v (returned m c n)) := by
  refine ⟨m,c,n,0,0,u,v,0,dvd_zero _,dvd_zero _,hu,hv,by decide,by decide,a,b,?_⟩
  rw [wait48,zeroSlot48 _ h]

theorem intact48 (gate : long48) (small : twoPrior48)
    (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (n : ℕ) (a b : Bool) :
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    (∀ c, serveT C hr hq T (stage m c n) ∧ met C hr hq (finish45 m c n)) ∧
    charge (Tube038.times (n+1)) = keys ∧ calibration gTwo (charge (Tube038.times (n+1))) = 3 ∧
    (whole46 C m n a b ↔ serviced42 C hr hq (stage m a (n+1)) (stage m b (n+1))) ∧
    (whole46 C m n a b → ∃ j l i k,
      clean46 (returned m a n) (returned m b n) j l ∧
      permitted48 i k ∧ det42 (mat42 i k) = (0,0) ∧
      15178497918 ≤ i ∧ 15178497918 ≤ k ∧ 543371827338 ≤ max i k ∧ 558550325256 ≤ i+k ∧
      back42 i k j ≠ zeroJ ∧ back42 i k l = zeroJ ∧
      ¬ regular47 (vec47 l) ∧ ¬ generated48 l) := by
  obtain ⟨full,serve,bill,price,eqv,_⟩ := intact46 C hc hr hq m n a b
  refine ⟨full,serve,bill,price,eqv,?_⟩
  intro h
  obtain ⟨j,l,i,k,ch,old,_,_,yes,no,off,_⟩ :=
    restrict47 (coarse47 (oldGate48 gate)) C hc hr hq m n a b h
  have z := singular42 i k l (occupied42 (recover46 ch).1).2 no
  obtain ⟨perm,row⟩ := gate i k old.1 old.2.1 z
  obtain ⟨u,v,maxi,total⟩ := length48 perm
  exact ⟨j,l,i,k,ch,perm,z,u,v,maxi,total,yes,no,off,forbidden48 small i k l row no⟩

end Seeker.Pull048
