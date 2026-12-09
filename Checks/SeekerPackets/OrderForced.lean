import Theorems.Thm_APFSib_the_turns_of_a_knock_come_in_one_forced_order_and_between_two_rings_side_by_side_no_order_is_fixed_every_run_keeps_each_rings_own_order_and_all_runs_end_alike
import OrderStage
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

open APFSib.E4AsWritten APFSib.OrderWithNoClock

def firstIndex (x : Ring) : Fin 8 := if (readD x).2 then 4 else 0
def unpack (j : Fin 8) (b : Bool) : D :=
  if j = 4 then (b,true) else (!b,false)
def runOf (x : Ring) (r : ℕ → Bits) (n : ℕ) :=
  r 0 = x.2 ∧ ∀ j, j < n → TurnsSome (!x.1) (r j) (r (j+1))

theorem heldCross (x : Ring) (h : held x) : eightStep (!!x.1) x.2 = x.2 := by
  rw [Bool.not_not]; exact h

theorem allStages (x : Ring) (h : held x) :
    runOf x (markers x) 4 ∧
    (∀ k, k ≤ 4 → ∀ u, TurnsSome (!x.1) (markers x k) u → k < 4 ∧ u = markers x (k+1)) ∧
    ∃ m : Fin 4 → Fin 8, Function.Injective m ∧
      ∀ r n, runOf x r n → ∀ k : Fin 4, k.val < n →
        ∀ i, r (k.val+1) i ≠ r k.val i ↔ i = m k := by
  have p := heldCross x h
  obtain ⟨m,inj,forces⟩ := every_run_in_any_order_turns_the_four_markers_of_a_knock_in_one_order
    (!x.1) x.2 p
  exact ⟨⟨rfl,(a_run_in_any_order_can_stop_only_after_four_moves _ _ p).1⟩,
    from_each_stage_of_a_knock_a_move_goes_to_the_next_stage_and_from_the_fourth_there_is_none _ _ p,
    m,inj,fun r n a => forces r n a.1 a.2⟩

theorem changeTable (x : Ring) (h : held x) :
    let j := firstIndex x
    let y := markers x 1
    (∀ i, y i ≠ x.2 i ↔ i = j) ∧ (j = 0 ∨ j = 4) ∧
    x.2 j = (!x.1) ∧ y j = x.1 ∧ markerBit y = x.1 ∧ unpack j (y j) = readD x := by
  rw [← Seeker.Core.normal x h]
  generalize readD x = d
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> decide

theorem firstForced (x : Ring) (h : held x) (y : Bits) (go : TurnsSome (!x.1) x.2 y) :
    let j := firstIndex x
    y = markers x 1 ∧ (∀ i, y i ≠ x.2 i ↔ i = j) ∧ (j = 0 ∨ j = 4) ∧
    x.2 j = (!x.1) ∧ y j = x.1 ∧ markerBit y = x.1 ∧ unpack j (y j) = readD x := by
  have e : y = markers x 1 := ((allStages x h).2.1 0 (by decide) y go).2
  subst y
  exact ⟨rfl,changeTable x h⟩

theorem actualRead (s : Room) (h : held (R s)) :
    TurnsSome (!signal s) (R s).2 (R (staged s)).2 ∧
    (∀ b, runs (sense b) (staged s) ↔ b = signal s) ∧
    (∀ y, TurnsSome (!signal s) (R s).2 y → y = (R (staged s)).2) := by
  have a := (allStages _ h).1.2 0 (by decide)
  refine ⟨?_,?_,?_⟩
  · rw [(firstChange s).2.1]; exact a
  · intro b
    rw [senseIff,(changeTable _ h).2.2.2.2.1]; exact Iff.rfl
  · intro y go
    rw [(firstChange s).2.1]
    exact (firstForced _ h y go).1

end Seeker.Order
