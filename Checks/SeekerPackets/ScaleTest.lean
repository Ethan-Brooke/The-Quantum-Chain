import ScaleRemote
import FieldContinuation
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
namespace Seeker.LinkedScale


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

def seen (C : NNReal) (s : Room) (a d u v : ℤ) :=
  InClassQO C gTwo (put relayLink (prepared s a d u v)) sameWord.val

theorem exactTest (C : NNReal) (hc : 1 ≤ C) (s : Room) (a d u v : ℤ) :
    seen C s a d u v ↔ (a,d) ≠ (u,v) := by
  refine Iff.trans ?_ (not_congr (cancelsExactly s a d u v))
  constructor
  · rintro ⟨⟨_,go⟩,_⟩
    exact mustOpen _ go
  · intro h
    exact (works C hc (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc)
      (Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc) _ h).2.1

theorem originalService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (s : Room) (a d u v : ℤ) (h : (a,d) ≠ (u,v)) :
    let r := prepared s a d u v
    let c := cutQ relayLink r
    let y := put relayLink (nextRoom r)
    Executes stepQO Coupling.trial (put relayLink r) y ∧
    InClassQO C gTwo (put relayLink r) sameWord.val ∧
    WriterBoundary.ServesAt C hr c (act (writer site) c) ∧ met C hr hq y ∧
    cheapest C hr hq sameWord ∧ resource gTwo sameWord.val = keys ∧ bill sameWord = 3 := by
  obtain ⟨run,admit,srv,done⟩ :=
    works C hc hr hq _ ((not_congr (cancelsExactly s a d u v)).mpr h)
  exact ⟨run,admit,srv,done,(bothMinimum C hc hr hq).1,Coupling.cost.2.1,atKeys Coupling.cost.2.1⟩

/-- Each test has one fixed reference. Quantifying over the available reference
    preparations is stronger than quantifying over words of an isolated system. -/
theorem separated (C : NNReal) (hc : 1 ≤ C) (s : Room) (a d a' d' : ℤ) :
    (∀ u v, seen C s a d u v ↔ seen C s a' d' u v) ↔ (a,d) = (a',d') := by
  constructor
  · intro h
    by_contra ne
    exact (exactTest C hc s a' d' a' d').mp
      ((h a' d').mp ((exactTest C hc s a d a' d').mpr ne)) rfl
  · rintro e
    cases e
    exact fun _ _ => Iff.rfl

theorem remoteSplit (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    let s := finalRoom true m
    let t := small true s
    let R := remote 1 1
    (∀ B, InClassQO B gTwo (put relayLink s) = InClassQO B gTwo (put relayLink t)) ∧
    InClassQO C gTwo (put relayLink (combine R s)) sameWord.val ∧
    ¬ InClassQO C gTwo (put relayLink (combine R t)) sameWord.val := by
  intro s t R
  have shape : s = shiftGrid s (axis true 24 (-24)) :=
    Prod.ext (Prod.ext rfl (pairValue m).2) rfl
  refine ⟨fun B => representative (atEnd m true) flat relayLink B,?_,?_⟩
  · have go := (exactTest C hc s 24 (-24) 1 1).mpr (by decide)
    exact (congrArg (fun w => InClassQO C gTwo (put relayLink (combine R w)) sameWord.val)
      shape).mpr go
  · exact fun h => ((exactTest C hc s 1 1 1 1).mp h) rfl

/-- A relative quarter turn with the reference untouched flips the writer guard.
    The same turn on the isolated packet is invisible to all continuations. -/
theorem relativeTurn (C : NNReal) (hc : 1 ≤ C) (s : Room) :
    let x := put relayLink (small true s)
    let y := put relayLink (shiftGrid s (axis true (-1) 1))
    y = rescale (0,1) x ∧
    (∀ B, InClassQO B gTwo y = InClassQO B gTwo x) ∧
    ¬ seen C s 1 1 1 1 ∧ seen C s (-1) 1 1 1 := by
  intro x y
  have e : y = rescale (0,1) x := by
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
    change axis true (-1) 1 = field (0,1) (axis true 1 1)
    unfold axis FieldNetwork.launch
    simp only [if_true,← CornerScalar.localized]
    rfl
  exact ⟨e,fun B => e.symm ▸ profile B (0,1) (by decide) x,
    fun a => (exactTest C hc s 1 1 1 1).mp a rfl,
    (exactTest C hc s (-1) 1 1 1).mpr (by decide)⟩

end Seeker.LinkedScale
