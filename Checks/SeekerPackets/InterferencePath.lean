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

def flank : V3 := ⟨0,2,0⟩
def upper (q : V3) : Bool := decide (0 < q.z)
def screen (b : Bool) (f : Field) : Field :=
  fun q => if upper q = b then f q else ⟨0,0,0,0⟩
def trip (b : Bool) (f : Field) := round3 (screen b (round3 f))

theorem tripMix (b : Bool) (d : Num4) (f g : Field) :
    trip b (mix d f g) = mix d (trip b f) (trip b g) := by
  have mask (u v : Field) : screen b (mix d u v) = mix d (screen b u) (screen b v) := by
    funext q
    by_cases e : upper q = b
    · simp [screen,mix,e]
    · simp [screen,mix,e,TwoWays.opOn,TwoWays.cmul,nadd]
  unfold trip round3
  simp only [mixTick,mask]

set_option maxHeartbeats 7000000 in
theorem homeBasis (b : Bool) :
    trip b north site = ⟨0,-2,0,0⟩ ∧ trip b south site = ⟨0,0,0,-2⟩ := by
  cases b <;> exact ⟨rfl,rfl⟩

def signed (b : Bool) : ℤ := if b then -1 else 1

set_option maxHeartbeats 7000000 in
theorem flankBasis (b : Bool) :
    trip b north flank = ⟨signed b,0,0,signed b⟩ ∧
    trip b south flank = ⟨0,signed b,-signed b,0⟩ := by
  cases b <;> exact ⟨rfl,rfl⟩

def sideMap (b : Bool) (d : Num4) : Num4 :=
  ⟨signed b * (d.r-d.z), signed b * (d.x+d.y),
   signed b * (-d.x-d.y), signed b * (d.r-d.z)⟩

theorem homePath (b : Bool) (d : Num4) :
    trip b (MarkGrid.onlyAt site d) site = TwoWays.cmul 0 (-2) d := by
  rw [expandAt,tripMix]
  unfold mix
  rw [(homeBasis b).1,(homeBasis b).2]
  apply Num4.ext <;> simp [TwoWays.opOn,TwoWays.cmul,nadd] <;> ring

theorem flankPath (b : Bool) (d : Num4) :
    trip b (MarkGrid.onlyAt site d) flank = sideMap b d := by
  rw [expandAt,tripMix]
  unfold mix
  rw [(flankBasis b).1,(flankBasis b).2]
  apply Num4.ext <;> simp [TwoWays.opOn,TwoWays.cmul,nadd,sideMap] <;> ring

end Seeker.Interference
