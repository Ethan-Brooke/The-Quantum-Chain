import DispatchUnit
import DispatchContact
import DispatchReturn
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
namespace Seeker.Dispatch


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open APFOne.RelativeRecombination (shifted secondKnock original_second_knock_executes)


theorem assembly (d e f g : D) (a b c i : Bool) (x : second d = a) (y : second e = b)
    (z : second f = c) (t : second g = i) :
    (Word.cons load ((loose d a).append (loose e b))).append ((loose f c).append (loose g i)) =
    Word.cons load ((fragment d).append ((fragment e).append ((fragment f).append (fragment g)))) := by
  subst a; subst b; subst c; subst i
  exact congrArg (Word.cons load)
    (Word.append_assoc (fragment d) (fragment e) ((fragment f).append (fragment g)))

theorem matchTrace (s : Room) (r : held (R s)) :
    prefixOf s (signal s) = trace s := by
  obtain ⟨b0,b1,b2,b3,_⟩ := sequenceOf s r
  exact assembly (code (preset s)) (code (u s)) (code (v s)) (code (w s))
    (signal s) true (!signal s) true b0 b1 b2 b3

theorem closedOperation (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let s := prior m
    let bit := (value (m.2 0) ^^ value (m.2 9))
    (∀ b, connected (preset s) b ↔ b = bit) ∧
    (∀ t, Passage (preset s) t ↔ t = z s) ∧
    Executes step (trace s) s (z s) ∧
    (probe C (v s) ↔ bit = true) ∧
    (∀ i : ServiceMemory.Inside, value ((z s).2.2 i) = value (s.2.2 i)) ∧
    Executes step tail (z s) (finalStateOf s) ∧ cls C (finalStateOf s) = cls C s := by
  have live : Live (prior m) := (Control.service C hc hr _ (namedLive m)).2.2.2.1
  have r : held (R (prior m)) := (Control.drives _).2.1
  have selectedBit : signal (prior m) = (value (m.2 0) ^^ value (m.2 9)) :=
    (Control.drives (named m)).2.2.2
  have finish := returnToService C hc hr _ live r
  refine ⟨?_,firstReturn _ r,realized _,?_,(preserved _ live r C).2.2,
    finish.1,finish.2.2.2.2.2.1⟩
  · intro b
    rw [firstOnly,(sequenceOf _ r).1,selectedBit]
  · rw [observedSix C hc _ live r,selectedBit]

end Seeker.Dispatch
