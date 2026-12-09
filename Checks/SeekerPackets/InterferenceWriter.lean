import InterferenceService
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

/-- Split the raw rejoined field, before the last six ticks into the actual writer. -/
def lastPart (b : Bool) (F : JField) := fly (lap (portion b (earlier F)))

set_option maxHeartbeats 15000000 in
theorem lateBasis (b : Bool) :
    trip b (six north) site = ⟨2,0,0,0⟩ ∧ trip b (six south) site = ⟨0,0,2,0⟩ := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem lateRow (b : Bool) (d : Num4) :
    trip b (six (MarkGrid.onlyAt site d)) site = TwoWays.cmul 2 0 d := by
  rw [expandAt,mixSix,tripMix]
  unfold mix
  rw [(lateBasis b).1,(lateBasis b).2]
  apply Num4.ext <;> simp [TwoWays.opOn,TwoWays.cmul,nadd] <;> ring

theorem maskedPair (b : Bool) (f g : Field) :
    portion b (pairF f g) = pairF f (screen b g) := by
  funext p q
  by_cases e : upper q = b
  · simp [portion,pairF,screen,e]
  · simp [portion,pairF,screen,e,TwoWaysGrid.a_pair_with_nothing_held_by_one_way]

theorem lateProduct (b : Bool) (d e : Num4) :
    lastPart b (pairF (MarkGrid.onlyAt site d) (MarkGrid.onlyAt site e)) site site =
      CornerScalar.joint (0,-8) (TwoWays.pairOf d e) := by
  unfold lastPart earlier
  rw [lapOne,lapTwo,lapTwo,lapTwo,maskedPair,lapOne,lapTwo]
  change TwoWays.pairOf (six (MarkGrid.onlyAt site d) site)
    (trip b (six (MarkGrid.onlyAt site e)) site) = _
  rw [leftTransfer,lateRow]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [CornerScalar.joint,CornerScalar.num,TwoWays.pairOf,TwoWays.cmul] <;> ring

theorem lateSum (b : Bool) (F G : JField) :
    lastPart b (addField F G) = addField (lastPart b F) (lastPart b G) := by
  have e (A B : JField) : portion b (addField A B) = addField (portion b A) (portion b B) := by
    funext p q
    by_cases h : upper q = b <;> simp [portion,addField,h,TwoWays.jadd,nadd,zeroJ]
  simp only [lastPart,earlier,lap,fly,(tickAdd _ _ _).1,(tickAdd _ _ _).2,e]

theorem actualTerm (b : Bool) (j : TwoWays.Joint2) :
    lastPart b (onlyAtJ site site j) site site = CornerScalar.joint (0,-8) j := by
  obtain ⟨d,e⟩ := j
  rw [splitAt,lateSum]
  unfold addField north south
  rw [lateProduct,lateProduct]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [CornerScalar.joint,CornerScalar.num,TwoWays.pairOf,TwoWays.cmul,TwoWays.jadd,nadd]

theorem actualSum (F : JField) :
    arrival F = addField (lastPart false F) (lastPart true F) := by
  have split : earlier F = addField (portion false (earlier F)) (portion true (earlier F)) := by
    funext p q
    cases h : upper q <;> simp [addField,portion,h,TwoWays.jadd,nadd,zeroJ]
  change fly (lap (earlier F)) = _
  conv => lhs; rw [split]
  simp only [lastPart,lap,fly,(tickAdd _ _ _).1,(tickAdd _ _ _).2]

end Seeker.Interference
