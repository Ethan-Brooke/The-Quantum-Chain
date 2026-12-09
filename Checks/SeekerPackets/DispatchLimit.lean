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


def nextCtx (g : Ctx) (b : Bool) : Ctx :=
  if b then ((g.1.1,g.1.2+1),g.2) else ((g.1.1+1,g.1.2),g.2)
def tick (g : Ctx) : (b : Bool) → Fr g (nextCtx g b)
  | false => .grid g.2 (.tick1 g.1)
  | true => .grid g.2 (.tick2 g.1)

theorem always {g : Ctx} (s : St g) (b : Bool) : runs (tick g b) s := by
  cases b <;> trivial

theorem extension {g : Ctx} (w : Word Fr gTwo g) (b : Bool) :
    charge (w.append (.single (tick g b))) = charge w := by
  rw [charge_append]
  have e : charge (.single (tick g b)) = ∅ := by
    cases b <;> simp [charge,Word.single,tick,keptByFragments,keptFrag,TiedGrid.kf]
  rw [e,Finset.union_empty]

theorem bothAfter {g : Ctx} (w : Word Fr gTwo g) (s : Room) (t : St g)
    (go : Executes step w s t) (b : Bool) :
    Executes step (w.append (.single (tick g b))) s (act (tick g b) t) :=
  (executes_append step _ _ _ _).mpr ⟨t,go,_,⟨always t b,rfl⟩,rfl⟩

theorem noSelection {g : Ctx} (C : NNReal) (w : Word Fr gTwo g) (s : Room) (b : Bool) :
    InClass C gTwo s ⟨_,w.append (.single (tick g b))⟩ ↔ InClass C gTwo s ⟨g,w⟩ := by
  constructor
  · rintro ⟨⟨z,a⟩,cost⟩
    obtain ⟨t,l,_⟩ := (executes_append step _ _ _ _).mp a
    change calibration gTwo (charge (w.append (.single (tick g b)))) ≤ _ at cost
    rw [extension] at cost
    exact ⟨⟨_,l⟩,cost⟩
  · rintro ⟨⟨t,a⟩,cost⟩
    refine ⟨⟨_,bothAfter w s t a b⟩,?_⟩
    change calibration gTwo (charge (w.append (.single (tick g b)))) ≤ _
    rw [extension]; exact cost

theorem impossible {g : Ctx} (C : NNReal) (w : Word Fr gTwo g) (s : Room) (b : Bool) :
    ¬ (InClass C gTwo s ⟨_,w.append (.single (tick g b))⟩ ∧
      ¬ InClass C gTwo s ⟨_,w.append (.single (tick g (!b)))⟩) := by
  rw [noSelection,noSelection]
  exact fun h => h.2 h.1

end Seeker.Dispatch
