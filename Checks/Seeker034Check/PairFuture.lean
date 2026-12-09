import PairRead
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
namespace Seeker.PairedRead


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

open Seeker.SourceReach

def survives (j : TwoWays.Joint2) :=
  j.2.r + j.2.y ≠ 0 ∨ j.2.x + j.2.z ≠ 0

def opens (j : TwoWays.Joint2) := j.1.r ≠ 0 ∨ j.1.x ≠ 0 ∨ survives j

theorem firstIff (j : TwoWays.Joint2) (m : Memory) :
    Downstream.signal (roomOf j m) ≠ zeroJ ↔ opens j := by
  rw [observe]
  simp [opens,survives,kept,FieldNetwork.opposed,zeroJ,lin,Prod.ext_iff]
  omega

theorem nextIff (j : TwoWays.Joint2) (m : Memory) :
    Downstream.signal (nextRoom (roomOf j m)) ≠ zeroJ ↔ survives j := by
  rw [observeAgain]
  simp [survives,FieldNetwork.opposed,zeroJ,Prod.ext_iff]
  omega

theorem retainedMode (j : TwoWays.Joint2) (m : Memory) (ok : opens j) {live : Bool}
    (e : survives j ↔ live = true) : Reuse.mode (nextRoom (roomOf j m)) live := by
  have h := (firstIff j m).mpr ok
  rw [observe] at h
  refine ⟨4*j.1.r,4*j.1.x,(lin j.2).r,(lin j.2).x,?_,h,?_⟩
  · rw [(afterWriter _).1,observe]
    rfl
  · rw [← e]
    unfold survives lin
    dsimp
    omega

theorem allUses (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (j : TwoWays.Joint2) (m : Memory) (bs : List Bool) :
    let x := roomOf j m
    let w := plan (false :: bs)
    let f := put relayLink (finishAll (false :: bs) x)
    charge w = keys ∧ calibration gTwo (charge w) = 3 ∧
    (InClassQO C gTwo (put relayLink x) ⟨gTwo,w⟩ ↔ opens j ∧ (survives j ∨ false ∉ bs)) ∧
    (opens j → (survives j ∨ false ∉ bs) →
      Executes stepQO w (put relayLink x) f ∧ served C hr hq (false :: bs) x) := by
  classical
  intro x w f
  let live := decide (survives j)
  have e : survives j ↔ live = true := decide_eq_true_iff.symm
  have priceW : charge w = keys := totalPrice false bs
  have sufficient (a : opens j) (b : survives j ∨ false ∉ bs) :
      Executes stepQO w (put relayLink x) f ∧ served C hr hq (false :: bs) x := by
    obtain ⟨run,_,srv,done⟩ := Downstream.works C hc hr hq _ ((firstIff j m).2 a)
    have allow : accepts live bs := by
      intro q mem
      rcases b with yes|no
      · exact .inr (e.mp yes)
      · cases q
        · exact False.elim (no mem)
        · exact .inl rfl
    obtain ⟨tail,full,_⟩ := allStagesPaid C hc hr hq bs (retainedMode j m a e) allow
    exact ⟨(executes_append stepQO Coupling.trial (plan bs) _ _).mpr
      ⟨_,run,tail⟩,run,srv,done,full⟩
  refine ⟨priceW,by rw [priceW]; exact ServingMotion.exact_bill site,⟨?_,?_⟩,sufficient⟩
  · rintro ⟨⟨t,go⟩,_⟩
    obtain ⟨u,g,h⟩ := (executes_append stepQO Coupling.trial (plan bs) _ _).mp go
    have yes := Downstream.mustOpen x g
    have a := (firstIff j m).mp yes
    have eq := uniqueQ _ g (Downstream.works C hc hr hq x yes).1
    subst u
    have cond := Reuse.necessary C hc bs (retainedMode j m a e) h
    refine ⟨a,or_iff_not_imp_right.mpr ?_⟩
    intro hh
    exact e.mpr ((cond false (not_not.mp hh)).resolve_left (by decide))
  · rintro ⟨a,b⟩
    refine ⟨⟨_,(sufficient a b).1⟩,?_⟩
    change calibration gTwo (charge w) ≤ _
    rw [priceW]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.PairedRead
