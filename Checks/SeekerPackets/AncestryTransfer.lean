import AncestryDelivery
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
namespace Seeker.Ancestry

open WriterBoundary (addField)

def observed (j : TwoWays.Joint2) :=
  gainPair false (arrival (TwoWaysGrid.onlyAtJ home home j) site site)

theorem splitRows (d e : Num4) :
    TwoWaysGrid.onlyAtJ home home (d,e) =
    addField (pairF unitA (MarkGrid.onlyAt home d)) (pairF unitB (MarkGrid.onlyAt home e)) := by
  unfold unitA unitB
  rw [pointPair,pointPair]
  funext p q
  by_cases h : p = home ∧ q = home
  · simp only [addField,TwoWaysGrid.onlyAtJ,if_pos h]
    apply Prod.ext <;> apply Num4.ext <;> simp [TwoWays.pairOf,TwoWays.cmul,TwoWays.jadd,nadd]
  · simp only [addField,TwoWaysGrid.onlyAtJ,if_neg h]
    rfl

theorem superpose (d e : Num4) : observed (d,e) =
    TwoWays.jadd (testAt ⟨1,0,0,0⟩ d) (testAt ⟨0,0,1,0⟩ e) := by
  unfold observed
  rw [splitRows,flightAdd]
  unfold addField testAt unitA unitB
  have k (a b : TwoWays.Joint2) : gainPair false (TwoWays.jadd a b) =
      TwoWays.jadd (gainPair false a) (gainPair false b) := by
    apply Prod.ext <;> apply Num4.ext <;> simp [gainPair,TwoWays.jadd,nadd]
  exact k _ _

def opposite (j : TwoWays.Joint2) := j.1.y = -j.2.r ∧ j.1.z = -j.2.x

theorem cancellation (d e : Num4) : observed (d,e) = zeroJ ↔
    d.r = e.x ∧ d.x = -e.r ∧ d.y = e.z ∧ d.z = -e.y := by
  rw [superpose,rawTransfer,rawTransfer,firstMap,firstMap,secondMap,secondMap]
  simp [TwoWays.jadd,nadd,TwoWays.pairOf,TwoWays.cmul,gainPair,zeroJ]
  omega

theorem opposition (d e : Num4) : opposite (observed (d,e)) ↔
    d.r - e.x = d.z + e.y ∧ d.x + e.r = e.z - d.y := by
  rw [superpose,rawTransfer,rawTransfer,firstMap,firstMap,secondMap,secondMap]
  simp [opposite,TwoWays.jadd,nadd,TwoWays.pairOf,TwoWays.cmul,gainPair]
  omega

end Seeker.Ancestry
