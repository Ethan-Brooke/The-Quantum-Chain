import ScaleMix
import ScaleService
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

theorem together (n : Amp) (F G : JField) :
    addField (field n F) (field n G) = field n (addField F G) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;> simp [addField,field,joint,num,cmul,TwoWays.jadd,nadd] <;> ring

theorem commonReference (n : Amp) (nz : n ≠ (0,0)) (R : JField) (s : Room)
    (L : LinksQ) (C : NNReal) :
    InClassQO C gTwo (put L (combine (field n R) (state n s))) =
    InClassQO C gTwo (put L (combine R s)) := by
  have e : put L (combine (field n R) (state n s)) = rescale n (put L (combine R s)) :=
    Prod.ext (Prod.ext (Prod.ext rfl (together n s.1.2 R)) rfl) rfl
  rw [e,profile C n nz]

theorem reachedRepresentative (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (hq : RespectsQ C) (b : Bool) (m : Memory) (bs : List Bool) (ok : accepts b bs) :
    let s := finalRoom b m
    let z := finishAll bs s
    let r := small b z
    let w := (schedule 0 b).append (plan bs)
    Executes stepQO w (loadAt flat relayLink true m) (put relayLink z) ∧
    InClassQO C gTwo (loadAt flat relayLink true m) ⟨gTwo,w⟩ ∧
    served C hr hq bs s ∧
    charge w = keys ∧ calibration gTwo (charge w) = 3 ∧
    (∀ N, fits (atSite r) N ↔ 1 ≤ N) ∧
    (∀ B, InClassQO B gTwo (put relayLink z) = InClassQO B gTwo (put relayLink r)) ∧
    met C hr hq (put relayLink z) ∧ met C hr hq (put relayLink r) ∧
    (InClassQO C gTwo (put relayLink r) sameWord.val ↔ b = true) := by
  intro s z r w
  obtain ⟨run,all,live⟩ := allStagesPaid C hc hr hq bs (lastMode b m) ok
  have eq : ∀ B, InClassQO B gTwo (put relayLink z) = InClassQO B gTwo (put relayLink r) :=
    fun B => representative (allCorners (atEnd m b) bs ok) flat relayLink B
  have go : Executes stepQO w (loadAt flat relayLink true m) (put relayLink z) :=
    (executes_append stepQO (schedule 0 b) (plan bs) _ _).mpr
      ⟨put relayLink s,(sameCycle C hc 0 m b).1,run⟩
  have pay : charge w = keys := by
    unfold w
    rw [charge_append,scheduleCost]
    cases bs with
    | nil => exact Finset.union_empty _
    | cons a l => rw [totalPrice,Finset.union_idempotent]
  have finalMet (xs : List Bool) (t : Room) (satisfied : met C hr hq (put relayLink t))
      (exec : served C hr hq xs t) :
      met C hr hq (put relayLink (finishAll xs t)) := by
    induction xs generalizing t with
    | nil => exact satisfied
    | cons a l ih => exact ih _ exec.2.2.1 exec.2.2.2
  have done : met C hr hq (put relayLink z) :=
    finalMet bs s (sameCycle C hc 0 m b).2.2.2.2.2.1 all
  refine ⟨go,⟨⟨_,go⟩,?_⟩,all,pay,?_,unitRoom b z,eq,done,?_,?_⟩
  · change calibration gTwo (charge w) ≤ _
    rw [pay]
    exact (ServingMotion.admitted_from_start C hc site Finset.univ).2
  · rw [pay]
    exact ServingMotion.exact_bill site
  · have cl : APFB01.physicalClass (InClassQO C gTwo) (put relayLink z) =
        APFB01.physicalClass (InClassQO C gTwo) (put relayLink r) := Quot.sound (eq C)
    unfold met at done ⊢
    rw [← cl]
    exact done
  · rw [← eq C]
    exact (gates C hc live false).1.trans (by simp [permit])

end Seeker.LinkedScale
