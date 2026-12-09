import OrderReference
import OrderOrbit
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
namespace Seeker.Order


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

open APFSib.E4AsWritten (TurnsSome)

def event (s : Room) := unpack (firstIndex (R s)) ((Frames s 1) (firstIndex (R s)))

theorem recovered (s : Room) (h : held (R s)) : event s = rightD s := by
  have g := (nativeOrder s h).1.2 0 (by decide)
  exact (firstForced (R s) h (Frames s 1) g).2.2.2.2.2.2

theorem readSequence (s : Room) (h : held (R s)) :
    let p := reference (event s)
    gatePair p (event s) = signal s ∧
    gatePair p (event (hand s)) = true ∧
    gatePair p (event (twice s)) = (!signal s) ∧
    gatePair p (event (hand (twice s))) = true := by
  obtain ⟨_,h1,e1⟩ := savedRings s h
  obtain ⟨_,h2,e2,_,_⟩ := half s h
  obtain ⟨_,h3,e3⟩ := savedRings (twice s) h2
  have a : pole (rightD s) = signal s := Contact.sideBit _ h
  dsimp only
  rw [recovered s h,recovered _ h1,recovered _ h2,recovered _ h3,e1,e3,e2,← a]
  exact realizes _

theorem pulseDirection (s : Room) (h : held (R s)) (q : Bool) :
    Executes step (beginRead q) s (staged s) ↔
      q = gatePair (reference (event s)) (event s) := by
  rw [(firstContact s h).2.1,(readSequence s h).1]

theorem markerAloneFails :
    ∃ x y : Ring, held x ∧ held y ∧ firstIndex x = firstIndex y ∧
      markerBit (markers x 1) ≠ markerBit (markers y 1) :=
  ⟨Seeker.RingTest.state (false,false),Seeker.RingTest.state (true,false),
    (stateFacts _).1,(stateFacts _).1,rfl,by decide⟩

end Seeker.Order
