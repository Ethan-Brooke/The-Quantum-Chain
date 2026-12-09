import DispatchPassage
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


def closeWire := draw (eqWire (.var 0) (.cross (.var 19))) (eqWire (.var 1) (.cross (.var 15)))
def ask : Word Fr gTwo gTwo := .cons closeWire (.cons (sense true) (.single (sense false)))
def observable (C : NNReal) (s : Room) := InClass C gTwo s ⟨gTwo,ask⟩

theorem askCost : charge ask ⊆ keys := by
  have no (b : Bool) : keptFrag gTwo gTwo gTwo (sense b) = ∅ := by
    cases b <;> exact Finset.map_empty _
  change keptFrag gTwo _ _ closeWire ∪ (keptFrag gTwo _ _ (sense true) ∪
    (keptFrag gTwo _ _ (sense false) ∪ ∅)) ⊆ keys
  rw [no,no,Finset.empty_union,Finset.empty_union,Finset.union_empty]
  exact wireCost _

theorem detectable (C : NNReal) (hc : 1 ≤ C) (s : Room) :
    observable C s ↔ homePhase s := by
  have e : pins (act closeWire s) = against (pins s) (reference (rightD s)) := by
    change (bit (eqWire (.var 0) (.cross (.var 19))) s,
      bit (eqWire (.var 1) (.cross (.var 15))) s) = _
    rw [eqBit,eqBit]
    rfl
  have h : (runs (sense true) (act closeWire s) ∧ runs (sense false) (act closeWire s)) ↔
      homePhase s := by
    change ((pins (act closeWire s)).1 = true ∧ (pins (act closeWire s)).2 = true) ↔ _
    rw [e]
    simp only [against,beq_iff_eq,homePhase,Prod.ext_iff]
  constructor
  · rintro ⟨⟨_,_,⟨_,rfl⟩,_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩,_⟩
    exact h.mp ⟨x,y⟩
  · intro y
    obtain ⟨l,r⟩ := h.mpr y
    have k : calibration gTwo keys ≤ C + 2 :=
      (ServingMotion.admitted_from_start C hc site Finset.univ).2
    exact ⟨⟨_,_,⟨trivial,rfl⟩,_,⟨l,rfl⟩,_,⟨r,rfl⟩,rfl⟩,
      le_trans (Nat.cast_le.mpr (Finset.card_le_card askCost)) k⟩

theorem firstPositive (C : NNReal) (hc : 1 ≤ C) (s : Room) (r : held (R s)) :
    ¬ observable C (u s) ∧ ¬ observable C (v s) ∧ ¬ observable C (w s) ∧ observable C (z s) := by
  obtain ⟨_,_,_,_,_,a,b,c,d,_⟩ := sequenceOf s r
  rw [detectable C hc,detectable C hc,detectable C hc,detectable C hc]
  exact ⟨a,b,c,d⟩

end Seeker.Dispatch
