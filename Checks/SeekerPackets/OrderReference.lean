import OrderForced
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

/-- A stationary gate sees a retained reference and the current heading.
    Any forced within-knock history from this held heading is also a function of it. -/
def schedule {M : Type} (save : D → M) (gate : M → D → Bool) : Prop :=
  ∀ x, gate (save x) x = pole x ∧ gate (save x) (J x) = true ∧
    gate (save x) (J (J x)) = (!pole x) ∧ gate (save x) (J (J (J x))) = true

def gatePair (stored current : D) := second (against stored current)

theorem realizes : schedule reference gatePair := by
  intro x
  obtain ⟨a,b,c,d,_⟩ := phaseLaw x
  exact ⟨a,b,c,d⟩

theorem visit (x y : D) :
    y = x ∨ y = J x ∨ y = J (J x) ∨ y = J (J (J x)) := by
  rcases x with ⟨a,b⟩; rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem onlyMatch (x y : D) : gatePair (reference x) y = false ↔ reference x = y := by
  rcases x with ⟨a,b⟩; rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem uniqueRule {M : Type} (save : D → M) (gate : M → D → Bool)
    (ok : schedule save gate) (x y : D) : gate (save x) y = gatePair (reference x) y := by
  obtain ⟨a,b,c,d⟩ := ok x
  obtain ⟨e,f,g,h⟩ := realizes x
  rcases visit x y with rfl|rfl|rfl|rfl
  · exact a.trans e.symm
  · exact b.trans f.symm
  · exact c.trans g.symm
  · exact d.trans h.symm

theorem mustRemember {M : Type} (save : D → M) (gate : M → D → Bool)
    (ok : schedule save gate) : Function.Injective save := by
  intro x y e
  have same := uniqueRule save gate ok x (reference x)
  rw [e,uniqueRule save gate ok y] at same
  have inv (d : D) : reference (reference d) = d := by
    obtain ⟨i,j⟩ := d; cases i <;> cases j <;> rfl
  have t := (onlyMatch y (reference x)).mp (same.trans ((onlyMatch x _).mpr rfl))
  exact (inv x).symm.trans ((congrArg reference t.symm).trans (inv y))

theorem oneBitFails (save : D → Bool) (gate : Bool → D → Bool) : ¬ schedule save gate := by
  intro h
  have card := Fintype.card_le_of_injective save (mustRemember _ _ h)
  change Fintype.card (Bool × Bool) ≤ Fintype.card Bool at card
  simp at card

theorem matchFromEvent (x : Ring) (h : held x) (y : Bits)
    (go : TurnsSome (!x.1) x.2 y) (p : D) :
    gatePair p (unpack (firstIndex x) (y (firstIndex x))) = gatePair p (readD x) := by
  rw [(firstForced x h y go).2.2.2.2.2.2]

end Seeker.Order
