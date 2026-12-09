import ReturnMarks
import GateWord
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
namespace Seeker.Return


open APFMark.Inside (readsCell firstOf secondOf firstRingWire secondRingWire firstCellIn
  secondCellIn Wire runWire sideAt)
open APFPaper5.K1.SideAndRing (held)

def L (s : St gTwo) := readsCell (firstOf s.2)
def R (s : St gTwo) := readsCell (secondOf s.2)
def pairWire (i : Fin 8) : Wire twoModulators.dims :=
  (fun k => .var k.val, fun j =>
    if j.val = 1+i.val then (firstRingWire firstCellIn).2 j
    else if j.val = 10+i.val then (secondRingWire secondCellIn).2 j
    else .var (2+j.val))
def changeBoth (i : Fin 8) : Fr gTwo gTwo :=
  .marks (0,0) (.wire twoModulators (pairWire i))
def update (i : Fin 8) (s : St gTwo) := act (changeBoth i) s

set_option maxHeartbeats 2500000 in
theorem pairedGate (i : Fin 8) (s : St gTwo) :
    L (update i s) = GateOrder.refresh i (L s) ∧
    R (update i s) = GateOrder.refresh i (R s) := by
  constructor <;> apply Prod.ext
  · fin_cases i <;> rfl
  · funext j; fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl
  · funext j; fin_cases i <;> fin_cases j <;> rfl

theorem freeChange (i : Fin 8) : keptFrag gTwo _ _ (changeBoth i) = ∅ := by
  have e (v : APFMark.Inside.St twoModulators) (k : Fin 2) :
      sideAt _ twoModulators.content k (runWire _ (pairWire i) v) =
      sideAt _ twoModulators.content k v := by fin_cases i <;> fin_cases k <;> rfl
  have a : APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators (pairWire i)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k mem
    obtain ⟨z,changed⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).mp mem
    exact changed (e z k)
  change (APFMark.Words.keptFrag twoModulators _ _ (.wire twoModulators (pairWire i))).map (inrE gTwo) = ∅
  rw [a,Finset.map_empty]

def pass : List (Fin 8) → Word Fr gTwo gTwo
  | [] => .nil _
  | i::is => .cons (changeBoth i) (pass is)
def settle : List (Fin 8) → St gTwo → St gTwo
  | [],s => s
  | i::is,s => settle is (update i s)
def order := GateOrder.settlingOrder ++ GateOrder.settlingOrder
def settled (s : St gTwo) := settle order s

theorem pairRun (xs : List (Fin 8)) (s : St gTwo) :
    Executes step (pass xs) s (settle xs s) ∧ charge (pass xs) = ∅ ∧
    (settle xs s).1 = s.1 ∧ L (settle xs s) = GateOrder.run xs (L s) ∧
    R (settle xs s) = GateOrder.run xs (R s) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons i xs ih =>
    obtain ⟨go,cost,grid,left,right⟩ := ih (update i s)
    refine ⟨⟨_,⟨trivial,rfl⟩,go⟩,?_,grid,?_,?_⟩
    · change keptFrag gTwo _ _ (changeBoth i) ∪ charge (pass xs) = ∅
      rw [freeChange,cost,Finset.empty_union]
    · rw [(pairedGate i s).1] at left
      exact left
    · rw [(pairedGate i s).2] at right
      exact right

theorem stableInput (xs : List (Fin 8)) (z : GateOrder.RingState) :
    (GateOrder.run xs z).1 = z.1 := by
  induction xs generalizing z with
  | nil => rfl
  | cons i xs ih => exact ih (GateOrder.refresh i z)

theorem bothSettled (s : St gTwo) :
    held (L (settled s)) ∧ held (R (settled s)) ∧
    (L (settled s)).1 = (L s).1 ∧ (R (settled s)).1 = (R s).1 := by
  obtain ⟨_,_,_,a,b⟩ := pairRun order s
  unfold settled
  rw [a,b]
  exact ⟨GateOrder.two_sweeps_settle _,GateOrder.two_sweeps_settle _,stableInput _ _,stableInput _ _⟩

end Seeker.Return
