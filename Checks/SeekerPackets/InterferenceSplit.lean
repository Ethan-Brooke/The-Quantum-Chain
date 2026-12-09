import InterferencePath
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

def portion (b : Bool) (F : JField) : JField :=
  fun p q => if upper q = b then F p q else zeroJ
def returned (b : Bool) (F : JField) := fly (portion b (fly F))

theorem recombine (F : JField) :
    sixAt true F = addField (returned false F) (returned true F) := by
  have eq : fly F = addField (portion false (fly F)) (portion true (fly F)) := by
    funext p q
    cases h : upper q <;> simp [addField,portion,h,TwoWays.jadd,nadd,zeroJ]
  change fly (fly F) = _
  conv => lhs; arg 1; rw [eq]
  simp only [returned,fly,(tickAdd _ _ _).2]

theorem pairRows (b : Bool) (j : TwoWays.Joint2) (q : V3) :
    returned b (onlyAtJ site site j) site q =
      (trip b (MarkGrid.onlyAt site j.1) q, trip b (MarkGrid.onlyAt site j.2) q) := by
  have l : (fun v => (onlyAtJ site site j site v).1) = MarkGrid.onlyAt site j.1 := by
    funext v
    by_cases e : v = site <;> simp [onlyAtJ,MarkGrid.onlyAt,e,zeroJ]
  have r : (fun v => (onlyAtJ site site j site v).2) = MarkGrid.onlyAt site j.2 := by
    funext v
    by_cases e : v = site <;> simp [onlyAtJ,MarkGrid.onlyAt,e,zeroJ]
  rw [← l,← r]
  have a (G : JField) : (fun v => (portion b G site v).1) = screen b (fun v => (G site v).1) := by
    funext v
    by_cases e : upper v = b <;> simp [portion,screen,e,zeroJ]
  have c (G : JField) : (fun v => (portion b G site v).2) = screen b (fun v => (G site v).2) := by
    funext v
    by_cases e : upper v = b <;> simp [portion,screen,e,zeroJ]
  let G := fly (onlyAtJ site site j)
  change (round3 (fun v => (portion b G site v).1) q,
    round3 (fun v => (portion b G site v).2) q) = _
  rw [a,c]
  rfl

theorem homeTerms (b : Bool) (j : TwoWays.Joint2) :
    returned b (onlyAtJ site site j) site site = CornerScalar.joint (0,-2) j := by
  rw [pairRows,homePath,homePath]
  rfl

theorem sideTerms (b : Bool) (j : TwoWays.Joint2) :
    returned b (onlyAtJ site site j) site flank = (sideMap b j.1,sideMap b j.2) := by
  rw [pairRows,flankPath,flankPath]

theorem destructive (j : TwoWays.Joint2) :
    sixAt true (onlyAtJ site site j) site flank = zeroJ := by
  rw [recombine]
  unfold addField
  rw [sideTerms,sideTerms]
  apply Prod.ext <;> apply Num4.ext <;> simp [TwoWays.jadd,nadd,sideMap,signed,zeroJ] <;> ring

end Seeker.Interference
