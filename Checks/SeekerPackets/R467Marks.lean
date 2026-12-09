import R467Flight
import R467Bound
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
namespace Seeker.RowBridge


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
set_option maxHeartbeats 180000

/-- One row-467 step here is exactly the original three-tick block.
It is a rest of the two listed B06 marks, though the field evolves. -/
def listed : Place Room Unit where
  out s := ((dMarksTwo 0).val s,(dMarksTwo 1).val s)
  step _ := advance

theorem listedRest (k : Unit) : listed.Rests k := fun _ => rfl

theorem listedSteps : OccupantSteps listed :=
  occupantSteps_of_rest_or_reentry listed (fun k => Or.inl (listedRest k))

theorem listedCanRest : listed.CanRest := ⟨(),listedRest ()⟩

theorem byMemory (x y : Room) (e : x.2 = y.2) : listed.out x = listed.out y := by
  rcases x with ⟨X,u⟩
  rcases y with ⟨Y,v⟩
  change u = v at e
  subst v
  rfl

theorem listedSame (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    listed.out (released false m) = listed.out (released true m) := by
  have e : (released false m).2 = (released true m).2 := (carriedForward C hc m).2
  exact byMemory (released false m) (released true m) e

theorem sameRecords (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    listed.recordProfile (released false m) = listed.recordProfile (released true m) :=
  (recordProfile_eq_iff listed listedSteps listedCanRest (released false m) (released true m)).mpr (listedSame C hc m)

theorem noRecordPrediction (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    ¬ ∃ f : ((Nat → Unit) → Nat → Bool → Prop) → Prop,
      ∀ a, f (listed.recordProfile (released a m)) ↔
        InClassQO C gTwo (endpoint m a) sameWord.val := by
  rintro ⟨f,h⟩
  have yes := (h false).mpr ((secondAdmission C hc false m).mpr rfl)
  have other := (congrArg f (sameRecords C hc m)).mp yes
  exact Bool.noConfusion ((secondAdmission C hc true m).mp ((h true).mp other))

/-- Even arbitrary initial encodings are allowed. A common row-467 schedule
is reused for each three-tick block. The same guard is read at all three cuts. -/
theorem noUniformRead {X K : Type} (P : Place X K) (ok : OccupantSteps P)
    (σ : Nat → K) (n : Nat) (m : Memory) (encode : Bool → X) (d : Bool × Bool → Prop) :
    let f := fun x => P.run σ x n
    ¬ ∀ a, (d (P.out (encode a)) ↔ ready (released a m)) ∧
      (d (P.out (f (encode a))) ↔ ready (advance (released a m))) ∧
      (d (P.out (f (f (encode a)))) ↔ ready (advance (advance (released a m)))) := by
  intro f h
  obtain ⟨a,b,c⟩ := guardTrace false m
  obtain ⟨i,j,k⟩ := guardTrace true m
  obtain ⟨u,v,w⟩ := h false
  obtain ⟨r,s,t⟩ := h true
  exact fiveRequired P.out f (scheduleExact P ok σ n) (fun x => d (P.out x))
    (fun _ _ e => iff_of_eq (congrArg d e)) (encode false) (encode true)
    (u.mpr a) (r.mpr i) (fun e => b (v.mp e)) (fun e => j (s.mp e))
    (w.mpr (c.mpr rfl)) (fun e => Bool.noConfusion (k.mp (t.mp e)))

end Seeker.RowBridge
