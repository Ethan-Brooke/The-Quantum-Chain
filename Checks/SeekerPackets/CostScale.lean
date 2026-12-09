import CostRoom
import Definitions.Def_APFSib_ATallyOfUnitWaysOnAJointEachACornerAndTheModulatorsTwoOutputsItsNumberATableOnPairsSummedOverTwoTalliesAndTheProductOfTwoUnitWays
import Theorems.Thm_APFSib_the_score_of_two_tallies_of_unit_ways_summed_over_pairs_is_the_product_of_their_numbers_part_by_part_with_itself_it_is_the_weight_and_the_number_is_all_that_the_score_can_tell
import Definitions.Def_APFB07a_ProtocolBinding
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
open Seeker.MarkPhase
open Seeker.Coupling
open Seeker.Derivation
open Seeker.Downstream APFClosedWorld.Occupant
open Seeker.RowBridge
open Seeker.FieldNetwork
open Seeker.Arrival
open Seeker.Reuse
namespace Seeker.Cost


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

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

open APFSib.UnitWays APFSib.JointWays APFSib.TallyThm

def timesRow (k : ℤ) (u : Num4) : Num4 := ⟨k*u.r,k*u.x,k*u.y,k*u.z⟩
def times (k : ℤ) (j : TwoWays.Joint2) := (timesRow k j.1,timesRow k j.2)

theorem evenFits (k : ℤ) (j : TwoWays.Joint2) (N : ℤ) :
    fits (times (2*k) j) N ↔ space (times (2*k) j) ≤ N := by
  have e (u : Num4) : parity (timesRow (2*k) u) := by
    simp only [parity,timesRow,mul_assoc]
    omega
  exact (leastRoom _ _).trans ⟨fun h => h.2.2,fun h => ⟨e _,e _,h⟩⟩

theorem inputScale (a : Bool) (k : ℤ) :
    (∃ N, fits (times k (FirstPairRecord.rawJoint a)) N) ↔ ∃ d : ℤ, k = 2*d := by
  constructor
  · rintro ⟨N,h⟩
    have e := ((leastRoom _ _).mp h).1.1
    cases a
    · change (k*1 + k*0) % 2 = 0 at e
      exact ⟨k/2,by omega⟩
    · change (k*(-1) + k*0) % 2 = 0 at e
      exact ⟨k/2,by omega⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,(evenFits d _ _).mpr le_rfl⟩

theorem rawFails (a : Bool) (N : ℤ) : ¬ fits (FirstPairRecord.rawJoint a) N := by
  intro h
  have e := ((leastRoom _ _).mp h).1.1
  cases a <;> revert e <;> decide

def atSite (s : Room) : TwoWays.Joint2 := s.1.2 site site

theorem pairSite (m : Memory) :
    atSite (finalRoom false m) = FieldNetwork.opposed 72 24 0 0 ∧
    atSite (finalRoom true m) = FieldNetwork.opposed 0 0 24 (-24) := by
  unfold atSite
  rw [(pairValue m).1,(pairValue m).2]
  exact ⟨rfl,rfl⟩

theorem exactSpace (m : Memory) (N : ℤ) :
    (fits (times 2 (FirstPairRecord.rawJoint true)) N ↔ 8 ≤ N) ∧
    (fits (times 2 (atSite (firstEnd false m))) N ↔ 8 ≤ N) ∧
    (fits (times 2 (atSite (firstEnd true m))) N ↔ 48 ≤ N) ∧
    (fits (times 2 (atSite (finalRoom false m))) N ↔ 144 ≤ N) ∧
    (fits (times 2 (atSite (finalRoom true m))) N ↔ 48 ≤ N) := by
  have u : atSite (firstEnd false m) = initialPair true := by
    change (released true m).1.2 site site = _
    rw [heldField]
    rfl
  have v : atSite (firstEnd true m) = latePair true := by
    change (lateFinish true m).1.2 site site = _
    rw [lateField]
    rfl
  rw [u,v,(pairSite m).1,(pairSite m).2]
  exact ⟨evenFits 1 _ _,evenFits 1 _ _,evenFits 1 _ _,evenFits 1 _ _,evenFits 1 _ _⟩

end Seeker.Cost
