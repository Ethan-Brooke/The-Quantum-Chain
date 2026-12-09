import InterferenceDelivery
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
open Seeker.Order
open Seeker.Interference
open APFPaper6.TwoWaysGrid (swapJ)
namespace Seeker.MarkPhase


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

/-- Reflect the second and third spatial axes about the served site. -/
def reflect (q : V3) : V3 := ⟨q.x,-q.y,-q.z⟩

def spin : Fin 3 → Num4 → Num4
  | ⟨0,_⟩, d => ⟨d.r,d.x,-d.y,-d.z⟩
  | ⟨1,_⟩, d => ⟨d.y,d.z,d.r,d.x⟩
  | ⟨2,_⟩, d => ⟨-d.z,d.y,d.x,-d.r⟩

def row (a : Fin 3) (f : Field) : Field := fun q => spin a (f (reflect q))

theorem exchange (a : Fin 3) (f : Field) :
    MarkGrid.tickField (a+1) (row a f) =
      row (a+1) (MarkGrid.tickField (a+1) f) := by
  funext q
  fin_cases a
  all_goals
    norm_num [row,spin,reflect,MarkGrid.tickField,MarkWorld.relay,MarkGrid.behind,
      MarkGrid.ahead,Fin.add_def,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

def right (a : Fin 3) (F : JField) : JField := fun p q =>
  (spin a (F p (reflect q)).1,spin a (F p (reflect q)).2)
def transpose (F : JField) : JField := fun p q => swapJ (F q p)
def left (a : Fin 3) (F : JField) := transpose (right a (transpose F))

theorem rightStep (a : Fin 3) (F : JField) :
    tickSecond (a+1) (right a F) = right (a+1) (tickSecond (a+1) F) := by
  funext p q
  exact Prod.ext (congrFun (exchange a (fun u => (F p u).1)) q)
    (congrFun (exchange a (fun u => (F p u).2)) q)

theorem rightStill (a k : Fin 3) (F : JField) :
    tickFirst k (right a F) = right a (tickFirst k F) := by
  funext p q
  fin_cases a <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [right,spin,tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay] <;> ring

theorem transFirst (k : Fin 3) (F : JField) :
    tickFirst k (transpose F) = transpose (tickSecond k F) := rfl

theorem transSecond (k : Fin 3) (F : JField) :
    tickSecond k (transpose F) = transpose (tickFirst k F) := rfl

theorem leftStep (a : Fin 3) (F : JField) :
    tickFirst (a+1) (left a F) = left (a+1) (tickFirst (a+1) F) := by
  unfold left
  rw [transFirst,rightStep,transSecond]

theorem leftStill (a k : Fin 3) (F : JField) :
    tickSecond k (left a F) = left a (tickSecond k F) := by
  unfold left
  rw [transSecond,rightStill,transFirst]

end Seeker.MarkPhase
