import DispatchBeat
import DispatchLimit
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


def firstMove (d : D) := (guard d).append (.single (tick gTwo (second d)))
def connected (s : Room) (b : Bool) : Prop :=
  ∃ d, second d = b ∧ ∃ z, Executes step (firstMove d) s z

theorem firstOnly (s : Room) (b : Bool) : connected s b ↔ b = direction s := by
  constructor
  · rintro ⟨d,rfl,z,h⟩
    obtain ⟨u,l,_⟩ := (executes_append step (guard d) _ s z).mp h
    rw [((guardIff _ _ _).mp l).1]
    rfl
  · rintro rfl
    exact ⟨code s,rfl,_,bothAfter _ _ _ ((guardIff (code s) s _).mpr ⟨rfl,rfl⟩) _⟩

theorem forced (s : Room) : ∃! b, connected s b :=
  ⟨_,(firstOnly s _).mpr rfl,fun b ok => (firstOnly s b).mp ok⟩

theorem alternative (s : Room) :
    ∃ z, Executes step ((guard (code s)).append (.single (tick gTwo (!direction s)))) s z :=
  ⟨_,bothAfter _ _ _ ((guardIff (code s) s _).mpr ⟨rfl,rfl⟩) _⟩

noncomputable abbrev keys := resource gTwo (pKeepTwo site).val

theorem wireCost (w : Wire twoModulators.dims) :
    keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators w)) ⊆ keys := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
  rw [keys,ServingMotion.original_records]
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem guardCost (d : D) : charge (guard d) ⊆ keys := by
  have no (b : Bool) : keptFrag gTwo gTwo gTwo (sense b) = ∅ := by
    cases b <;> exact Finset.map_empty _
  have h : keptFrag gTwo gTwo gTwo (testWire d) ⊆ keys := wireCost _
  change keptFrag gTwo _ _ (testWire d) ∪ (keptFrag gTwo _ _ (sense true) ∪
    (keptFrag gTwo _ _ (sense false) ∪ (keptFrag gTwo _ _ (testWire d) ∪ ∅))) ⊆ keys
  rw [no,no,Finset.empty_union,Finset.empty_union,Finset.union_empty,Finset.union_self]
  exact h

theorem connectedPaid (C : NNReal) (hc : 1 ≤ C) (s : Room) (b : Bool) :
    (∃ d, second d = b ∧ InClass C gTwo s ⟨_,firstMove d⟩) ↔ b = direction s := by
  constructor
  · rintro ⟨d,e,⟨z,h⟩,_⟩
    exact (firstOnly s b).mp ⟨d,e,z,h⟩
  · rintro rfl
    refine ⟨code s,rfl,(noSelection C _ s _).mpr ⟨⟨_,(guardIff _ _ _).mpr ⟨rfl,rfl⟩⟩,?_⟩⟩
    have k : calibration gTwo keys ≤ C + 2 :=
      (ServingMotion.admitted_from_start C hc site Finset.univ).2
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (guardCost _))) k

theorem cost (d : D) : charge (fragment d) ⊆ keys := by
  have z (b : Bool) : charge (block b) = ∅ := by
    cases b
    · exact TicksBeforePair.free
    · exact SourceHandoff.free
  have k : charge (.single secondKnock) ⊆ keys := by
    change keptFrag gTwo _ _ secondKnock ∪ ∅ ⊆ keys
    rw [Finset.union_empty]
    exact wireCost _
  rw [fragment,charge_append,charge_append,z,Finset.empty_union]
  exact Finset.union_subset (guardCost _) k

end Seeker.Dispatch
