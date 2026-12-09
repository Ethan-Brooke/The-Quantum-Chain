import DispatchOrbit
import FieldPolicy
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


/-- Stop on the first positive return of the observable relation, with no counter argument. -/
inductive Passage : Room → Room → Prop
  | last {s t : Room} {b : Bool} : Edge s b t → homePhase t → Passage s t
  | more {s t u : Room} {b : Bool} : Edge s b t → ¬homePhase t → Passage t u → Passage s u

theorem advancesOnce (s : Room) : Edge s (direction s) (beat s) :=
  (edgeIff _ _ _).mpr ⟨rfl,rfl⟩

theorem deterministic {s u v : Room} (a : Passage s u) (b : Passage s v) : u = v := by
  induction a with
  | @last s t i e home =>
    have f := ((edgeIff _ _ _).mp e).2
    cases b with
    | last d _ => exact f.trans ((edgeIff _ _ _).mp d).2.symm
    | more d away _ => exact False.elim (away (((edgeIff _ _ _).mp d).2.trans f.symm ▸ home))
  | @more s t u i e away _ ih =>
    have f := ((edgeIff _ _ _).mp e).2
    cases b with
    | last d home => exact False.elim (away ((f.trans ((edgeIff _ _ _).mp d).2.symm) ▸ home))
    | more d _ tail =>
      apply ih
      rwa [((edgeIff _ _ _).mp d).2,← f] at tail

theorem firstReturn (s : Room) (r : held (R s)) (t : Room) :
    Passage (preset s) t ↔ t = z s := by
  obtain ⟨_,_,_,_,_,a,b,c,d,_⟩ := sequenceOf s r
  have ok : Passage (preset s) (z s) :=
    .more (advancesOnce _) a (.more (advancesOnce _) b
      (.more (advancesOnce _) c (.last (advancesOnce _) d)))
  exact ⟨fun h => deterministic h ok,fun e => e.symm ▸ ok⟩

def trace (s : Room) : Word Fr gTwo gTwo :=
  .cons load ((fragment (code (preset s))).append
    ((fragment (code (u s))).append ((fragment (code (v s))).append (fragment (code (w s))))))

theorem realized (s : Room) : Executes step (trace s) s (z s) := by
  have ok (t : Room) : Executes step (fragment (code t)) t (beat t) :=
    (fires _ _ _).mpr ⟨rfl,rfl⟩
  exact ⟨preset s,⟨trivial,rfl⟩,(executes_append step _ _ _ _).mpr
    ⟨_,ok _,(executes_append step _ _ _ _).mpr
      ⟨_,ok _,(executes_append step _ _ _ _).mpr ⟨_,ok _,ok _⟩⟩⟩⟩

theorem observedSix (C : NNReal) (hc : 1 ≤ C) (s : Room) (live : Live s) (r : held (R s)) :
    probe C (v s) ↔ signal s = true := by
  rw [probeIff C hc]
  change gainPair false ((v s).1.2 site site) ≠ zeroJ ↔ _
  rw [(gridCycle s r).1]
  exact writerAtSix _ _ live

end Seeker.Dispatch
