import DispatchGuard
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


def second (d : D) := !(d.1 && d.2)
def block (b : Bool) := if b then SourceHandoff.ingress else TicksBeforePair.ticks
def fieldStep (b : Bool) (F : JField) := if b then fly F else lap F
def move (b : Bool) (s : Room) := withBook s.1.1 s.2 (fieldStep b s.1.2)
def fragment (d : D) := (guard d).append ((block (second d)).append (.single secondKnock))
def direction (s : Room) := second (code s)
def beat (s : Room) := shifted (move (direction s) (undone (code s) s))

theorem advances (b : Bool) (s : Room) :
    Executes step (block b) s (move b s) := by
  cases b <;> exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem fires (s t : Room) (d : D) :
    Executes step (fragment d) s t ↔ d = code s ∧ t = beat s := by
  have unique : Executes step (fragment (code s)) s (beat s) :=
    (executes_append step _ _ _ _).mpr ⟨_,(guardIff _ _ _).mpr ⟨rfl,rfl⟩,
      (executes_append step _ _ _ _).mpr ⟨_,advances _ _,original_second_knock_executes _⟩⟩
  constructor
  · intro a
    obtain ⟨u,b,_⟩ := (executes_append step (guard d) _ _ _).mp a
    have e := ((guardIff _ _ _).mp b).1
    subst d
    exact ⟨rfl,endpoint _ a unique⟩
  · rintro ⟨rfl,rfl⟩; exact unique

/-- Restricted composition hypothesis. Only complete guarded moves participate. -/
def Edge (s : Room) (b : Bool) (t : Room) :=
  ∃ d, Executes step (fragment d) s t ∧ second d = b

theorem edgeIff (s t : Room) (b : Bool) :
    Edge s b t ↔ b = direction s ∧ t = beat s := by
  constructor
  · rintro ⟨d,go,rfl⟩
    obtain ⟨rfl,rfl⟩ := (fires _ _ _).mp go
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨_,(fires _ _ _).mpr ⟨rfl,rfl⟩,rfl⟩

theorem unchanged (s t : Room) (e : s.2.2 = t.2.2) :
    L s = L t ∧ R s = R t := by
  cases s with
  | mk g m =>
    cases t with
    | mk g' n =>
      obtain ⟨a,b⟩ := m
      obtain ⟨c,d⟩ := n
      change b = d at e
      subst d
      exact ⟨rfl,rfl⟩

theorem knock (s : Room) (r : held (R s)) :
    L (shifted s) = L s ∧ held (R (shifted s)) ∧
    rightD (shifted s) = J (rightD s) ∧ pins (shifted s) = pins s := by
  have eq := APFMark.Wired.a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part s.2
  have t := APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs (secondOf s.2) r
  change readsCell (firstOf (knockSecond s.2)) = _ ∧ held (readsCell (secondOf (knockSecond s.2))) ∧
    readD (readsCell (secondOf (knockSecond s.2))) = _ ∧ _
  rw [eq.1,eq.2]
  exact ⟨rfl,t.1,Prod.ext t.2.1 t.2.2,rfl⟩

theorem clock (s : Room) (r : held (R s)) :
    L (beat s) = L s ∧ held (R (beat s)) ∧
    rightD (beat s) = J (rightD s) ∧ pins (beat s) = pins s := by
  let u := move (direction s) (undone (code s) s)
  obtain ⟨a,b⟩ := unchanged u s (undonePins _ s).2.1
  have hu : held (R u) := b.symm ▸ r
  obtain ⟨l,h,t,p⟩ := knock u hu
  exact ⟨l.trans a,h,t.trans (congrArg J (congrArg readD b)),p.trans (undonePins _ s).1⟩

theorem grid (s : Room) :
    (beat s).1.1 = s.1.1 ∧ (beat s).1.2 = fieldStep (direction s) s.1.2 := ⟨rfl,rfl⟩

end Seeker.Dispatch
