import DispatchClosure
import DispatchEnd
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
abbrev Bits := Fin 8 → Bool
abbrev Ring := APFPaper5.K1.SideAndRing.St

def crossDrive : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (feedBack twoModulators 1 9))
def advance (c : GCtx) : Fr (c,twoModulators) (c,twoModulators) :=
  .marks c (.wire twoModulators (secondRingWire secondCellIn))
def refresh (s : Room) : Room := act (advance (0,0)) s
def fire (s : Room) := refresh (act crossDrive s)
def detector : Expr := .beside (.var 12) (.var 16)
def showChange := draw detector (.cross detector)
def staged (s : Room) := act showChange (fire s)
def ringStep (x : Ring) : Ring := (x.1,eightStep x.1 x.2)
def crossed (x : Ring) : Ring := (!x.1,x.2)
def markers (x : Ring) (n : ℕ) := settle eightStep (!x.1) n x.2
def markerBit (y : Bits) := y 0 || y 4

theorem update (s : Room) : L (refresh s) = L s ∧ R (refresh s) = ringStep (R s) := by
  constructor <;> apply Prod.ext
  · rfl
  · funext j; fin_cases j <;> rfl
  · rfl
  · funext j; fin_cases j <;> rfl

theorem crossing (s : Room) :
    L (act crossDrive s) = L s ∧ R (act crossDrive s) = crossed (R s) := by
  constructor <;> apply Prod.ext
  · rfl
  · funext j; fin_cases j <;> rfl
  · rfl
  · funext j; fin_cases j <;> rfl

theorem firstChange (s : Room) :
    L (staged s) = L s ∧ R (staged s) = (!signal s,markers (R s) 1) ∧
    pins (staged s) = (markerBit (markers (R s) 1),!markerBit (markers (R s) 1)) ∧
    (staged s).1 = s.1 := by
  obtain ⟨a,b⟩ := unchanged (staged s) (fire s) (internal _ _ _)
  have h : R (fire s) = (!signal s,markers (R s) 1) :=
    (update _).2.trans (congrArg ringStep (crossing s).2)
  refine ⟨a.trans ((update _).1.trans (crossing s).1),b.trans h,?_,rfl⟩
  change (markerBit (R (fire s)).2,!markerBit (R (fire s)).2) = _
  rw [h]

theorem senseIff (s : Room) (q : Bool) :
    runs (sense q) (staged s) ↔ q = markerBit (markers (R s) 1) := by
  have p := (firstChange s).2.2.1
  cases q
  · change (pins (staged s)).2 = true ↔ _
    rw [p]
    cases markerBit (markers (R s) 1) <;> decide
  · change (pins (staged s)).1 = true ↔ _
    rw [p]
    exact eq_comm

def finishKnock (s : Room) := refresh (refresh (refresh (staged s)))
theorem completed (s : Room) : L (finishKnock s) = L s ∧
    R (finishKnock s) = APFPaper5.K1.SideAndRing.knock (R s) := by
  unfold finishKnock
  simp only [(update _).1,(update _).2,(firstChange _).1,(firstChange _).2.1]
  exact ⟨trivial,rfl⟩

end Seeker.Order
