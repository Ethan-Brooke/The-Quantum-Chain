import OrderFork
import OrderGate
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
namespace Seeker.Interference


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

def emptyRow (F : JField) : Prop := ∀ q, F site q = zeroJ

theorem firstLeaves (j : TwoWays.Joint2) : emptyRow (lap (onlyAtJ site site j)) := by
  obtain ⟨d,e⟩ := j
  rw [splitAt]
  have add (F G : JField) : lap (addField F G) = addField (lap F) (lap G) := by
    simp only [lap,(tickAdd _ _ _).1]
  rw [add,lapOne,lapOne]
  intro q
  have n : round3 north site = ⟨0,0,0,0⟩ := rfl
  have s : round3 south site = ⟨0,0,0,0⟩ := rfl
  unfold addField pairF
  rw [n,s,(TwoWaysGrid.a_pair_with_nothing_held_by_one_way _).1,
    (TwoWaysGrid.a_pair_with_nothing_held_by_one_way _).1]
  rfl

theorem staysEmpty (a : Fin 3) (F : JField) (e : emptyRow F) : emptyRow (tickSecond a F) := by
  intro q
  unfold emptyRow at e
  simp only [tickSecond,e]
  rfl

/-- This includes arbitrary phase shifts or deletion at the middle cut. -/
theorem absent (j : TwoWays.Joint2) (T : JField → JField)
    (localZero : ∀ F p q, F p q = zeroJ → T F p q = zeroJ) :
    emptyRow (fly (T (lap (onlyAtJ site site j)))) := by
  apply staysEmpty
  apply staysEmpty
  apply staysEmpty
  exact fun q => localZero _ _ _ (firstLeaves j q)

def weight (d : Num4) := d.r^2 + d.x^2 + d.y^2 + d.z^2
def mass (j : TwoWays.Joint2) := weight j.1 + weight j.2

theorem relayBalance (d : Num4) : weight (MarkWorld.relay d) = 2 * weight d := by
  unfold weight MarkWorld.relay
  dsimp
  ring

def fan (j : TwoWays.Joint2) : TwoWays.Joint2 := (MarkWorld.relay j.1, MarkWorld.relay j.2)

theorem sameBalance (j : TwoWays.Joint2) :
    mass (fan j) = 2 * mass j ∧ mass (fan (TwoWaysGrid.swapJ j)) = 2 * mass j := by
  have e : mass (TwoWaysGrid.swapJ j) = mass j := by
    simp only [mass,weight,TwoWaysGrid.swapJ]
    ring
  constructor <;> simp only [fan,mass,relayBalance] <;> unfold mass at e <;> linarith

end Seeker.Interference
