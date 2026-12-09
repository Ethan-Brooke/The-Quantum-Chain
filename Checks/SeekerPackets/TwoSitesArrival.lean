import TwoSitesAutonomous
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
namespace Seeker.FieldNetwork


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
set_option maxHeartbeats 6000000

/-- Test the incoming joint after propagation. The index is a length of
the derivation. Neither transition reads it. -/
inductive FirstHome : JField → JField → ℕ → Prop where
  | stop {F} : localStep relayLink F site site ≠ zeroJ →
      FirstHome F (localStep relayLink F) 1
  | more {F G n} : localStep relayLink F site site = zeroJ →
      FirstHome (localStep relayLink F) G n → FirstHome F G (n+1)

theorem uniqueHome {F G H : JField} {n m : ℕ} (a : FirstHome F G n)
    (b : FirstHome F H m) : G = H ∧ n = m := by
  induction a generalizing H m with
  | stop h =>
    cases b with
    | stop => exact ⟨rfl,rfl⟩
    | more e _ => exact (h e).elim
  | more e _ ih =>
    cases b with
    | stop h => exact (h e).elim
    | more _ t =>
      obtain ⟨rfl,rfl⟩ := ih t
      exact ⟨rfl,rfl⟩

theorem firstArrival (j : TwoWays.Joint2)
    (live : twiceQ relayLink (onlyAtJ site site j) site site ≠ zeroJ) :
    FirstHome (onlyAtJ site site j) (twiceQ relayLink (onlyAtJ site site j)) 6 := by
  let F := onlyAtJ site site j
  have h1 := carryLayer relayLink 1 (F := F) (startLayer j)
  have h2 := carryLayer relayLink 2 (F := tick relayLink 1 F) h1
  have h3 := carryLayer relayLink 0 (F := tick relayLink 2 (tick relayLink 1 F)) h2
  have h4 := carryLayer relayLink 1 (F := passage relayLink F) h3
  have h5 := carryLayer relayLink 2 (F := tick relayLink 1 (passage relayLink F)) h4
  have n1 : ¬ band 1 site := by simp [band,site]
  have n2 : ¬ band 2 site := by simp [band,site]
  have z : passage relayLink F site site = zeroJ := by rfl
  have e := (sixLocal relayLink j).2
  rw [← e] at live ⊢
  apply FirstHome.more
  · rw [noClock relayLink 1 (F := F) (startLayer j)]
    exact h1 site site n1
  unfold cycle3
  rw [noClock relayLink 1 (F := F) (startLayer j)]
  apply FirstHome.more
  · rw [noClock relayLink 2 (F := tick relayLink 1 F) h1]
    exact h2 site site n2
  rw [noClock relayLink 2 (F := tick relayLink 1 F) h1]
  apply FirstHome.more
  · rw [noClock relayLink 0 (F := tick relayLink 2 (tick relayLink 1 F)) h2]
    exact z
  rw [noClock relayLink 0 (F := tick relayLink 2 (tick relayLink 1 F)) h2]
  change FirstHome (passage relayLink F) (cycle3 relayLink (passage relayLink F)) 3
  apply FirstHome.more
  · rw [noClock relayLink 1 (F := passage relayLink F) h3]
    exact h4 site site n1
  unfold cycle3
  rw [noClock relayLink 1 (F := passage relayLink F) h3]
  apply FirstHome.more
  · rw [noClock relayLink 2 (F := tick relayLink 1 (passage relayLink F)) h4]
    exact h5 site site n2
  apply FirstHome.stop
  rw [noClock relayLink 2 (F := tick relayLink 1 (passage relayLink F)) h4,
      noClock relayLink 0 (F := tick relayLink 2 (tick relayLink 1 (passage relayLink F))) h5]
  rw [e] at live
  exact live

theorem bothArrivals (a : Bool) (m : Memory) :
    FirstHome (Coupling.source a) (twiceQ relayLink (Coupling.source a)) 6 ∧
    FirstHome (released a m).1.2 (twiceQ relayLink (released a m).1.2) 6 := by
  rw [heldField]
  exact ⟨firstArrival (FirstPairRecord.rawJoint a) (by cases a <;> decide),
    firstArrival (initialPair a) (by cases a <;> decide)⟩

end Seeker.FieldNetwork
