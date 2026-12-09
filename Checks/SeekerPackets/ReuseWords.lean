import ReuseMode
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
namespace Seeker.Reuse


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

def plan : List Bool → Word Fr gTwo gTwo
  | [] => .nil _
  | b :: bs => (leg b).append (plan bs)
def accepts (live : Bool) (bs : List Bool) := ∀ b ∈ bs, permit b live
def finishAll : List Bool → Room → Room
  | [],s => s
  | b :: bs,s => finishAll bs (leave b s)

def served (C : NNReal) (hr : Respects C) (hq : RespectsQ C) : List Bool → Room → Prop
  | [],_ => True
  | b :: bs,s =>
    Executes stepQO (leg b) (put relayLink s) (put relayLink (leave b s)) ∧
    WriterBoundary.ServesAt C hr (cutQ relayLink (enter b s))
      (act (writer site) (cutQ relayLink (enter b s))) ∧
    met C hr hq (put relayLink (leave b s)) ∧ served C hr hq bs (leave b s)

theorem totalPrice (b : Bool) (bs : List Bool) : charge (plan (b :: bs)) = keys := by
  induction bs generalizing b with
  | nil => simp [plan,charge_append,price,show charge (.nil gTwo) = ∅ from rfl]
  | cons a xs ih => rw [plan,charge_append,price,ih,Finset.union_idempotent]

theorem runOne (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    {s : Room} {live : Bool} (h : mode s live) (b : Bool) (ok : permit b live) :
    Executes stepQO (leg b) (put relayLink s) (put relayLink (leave b s)) ∧
    WriterBoundary.ServesAt C hr (cutQ relayLink (enter b s))
      (act (writer site) (cutQ relayLink (enter b s))) ∧
    met C hr hq (put relayLink (leave b s)) := by
  have yes := (gates C hc h b).2.mpr ok
  cases b
  · obtain ⟨run,_,full,done⟩ := works C hc hr hq s yes
    exact ⟨run,full,done⟩
  · obtain ⟨_,_,_,full,run,_,done⟩ := beforeAndAfter C hc hr hq s yes
    exact ⟨run,full,done⟩

theorem allStagesPaid (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    {live : Bool} (bs : List Bool) {s : Room} (h : mode s live) (ok : accepts live bs) :
    Executes stepQO (plan bs) (put relayLink s) (put relayLink (finishAll bs s)) ∧
    served C hr hq bs s ∧ mode (finishAll bs s) live := by
  induction bs generalizing s with
  | nil => exact ⟨rfl,trivial,h⟩
  | cons b xs ih =>
    have yes := ok b (by simp)
    obtain ⟨run,full,done⟩ := runOne C hc hr hq h b yes
    obtain ⟨tail,all,rest⟩ := ih (preserved h b yes) (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    exact ⟨(executes_append stepQO (leg b) (plan xs) _ _).mpr ⟨_,run,tail⟩,⟨run,full,done,all⟩,rest⟩

theorem necessary (C : NNReal) (hc : 1 ≤ C) {live : Bool} (bs : List Bool)
    {s : Room} (h : mode s live) {y : StQ gTwo}
    (run : Executes stepQO (plan bs) (put relayLink s) y) : accepts live bs := by
  induction bs generalizing s with
  | nil => simp [accepts]
  | cons b xs ih =>
    obtain ⟨z,left,right⟩ := (executes_append stepQO (leg b) (plan xs) _ _).mp run
    have adm : InClassQO C gTwo (put relayLink s) ⟨gTwo,leg b⟩ := by
      refine ⟨⟨_,left⟩,?_⟩
      change calibration gTwo (charge (leg b)) ≤ _
      rw [price]
      exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
    have yes := (gates C hc h b).1.mp adm
    have native := (runOne C hc (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc)
      (Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc) h b yes).1
    have eq := uniqueQ _ left native
    subst z
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact yes
    · exact ih (preserved h b yes) right x mem

theorem exactLanguage (C : NNReal) (hc : 1 ≤ C) {live : Bool} {s : Room} (h : mode s live)
    (b : Bool) (bs : List Bool) :
    InClassQO C gTwo (put relayLink s) ⟨gTwo,plan (b :: bs)⟩ ↔
      (live = true ∨ false ∉ (b :: bs)) := by
  have iff : accepts live (b :: bs) ↔ (live = true ∨ false ∉ (b :: bs)) := by
    constructor
    · intro ok
      by_cases l : live = true
      · exact .inl l
      · exact .inr (fun bad => l ((ok false bad).resolve_left (by decide)))
    · intro e a ha
      rcases e with l|n
      · exact .inr l
      · cases a
        · exact (n ha).elim
        · exact .inl rfl
  rw [← iff]
  constructor
  · rintro ⟨⟨_,go⟩,_⟩
    exact necessary C hc _ h go
  · intro ok
    have go := (allStagesPaid C hc (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc)
      (Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc) _ h ok).1
    refine ⟨⟨_,go⟩,?_⟩
    change calibration gTwo (charge (plan (b :: bs))) ≤ _
    rw [totalPrice]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2

end Seeker.Reuse
