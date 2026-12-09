import CostScale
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

def burden (k : ℤ) (s : Room) := space (times k (atSite s))

theorem gainFloor (a b c d : ℤ) :
    8 * (norm a b + norm c d) ≤ norm (-18*a+6*b) (-6*a-18*b) + norm (8*d) (-8*c) := by
  have ha : 8 * norm a b ≤ norm (-18*a+6*b) (-6*a-18*b) := by unfold norm; omega
  have hb : 8 * norm c d ≤ norm (8*d) (-8*c) := by unfold norm; omega
  rw [mul_add]
  exact add_le_add ha hb

theorem atLaunch {s : Room} (a b c d k : ℤ)
    (e : s.1.2 = FieldNetwork.launch a b c d) :
    burden k s = norm (k*a) (k*b) + norm (k*c) (k*d) := by
  unfold burden atSite
  rw [e]
  change (norm (k*0) (k*0) + norm (k*a) (k*b)) +
    (norm (k*c) (k*d) + norm (k*0) (k*0)) = _
  simp [show norm 0 0 = 0 by rfl]

theorem grows (k : ℤ) {s : Room} {b : Bool} (h : mode s b) :
    8 * burden k s ≤ burden k (leave true s) := by
  obtain ⟨a,b,c,d,e,_⟩ := h
  rw [atLaunch _ _ _ _ k e,atLaunch _ _ _ _ k (longField s a b c d e)]
  convert gainFloor (k*a) (k*b) (k*c) (k*d) using 2 <;> ring_nf

theorem many (k : ℤ) (n : ℕ) {b : Bool} {s : Room} (h : mode s b) :
    8^n * burden k s ≤ burden k (finishAll (List.replicate n true) s) := by
  induction n generalizing s with
  | zero => simp [finishAll]
  | succ n ih =>
    rw [List.replicate_succ,finishAll,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (grows k h) (by positivity : (0:ℤ) ≤ 8^n)).trans
      (ih (preserved h true (.inl rfl)))

theorem positiveStart (k : ℤ) (hk : 0 < k) (b : Bool) (m : Memory) :
    1 ≤ burden k (finalRoom b m) := by
  cases b
  · rw [atLaunch _ _ _ _ k (pairValue m).1]
    unfold norm
    omega
  · rw [atLaunch _ _ _ _ k (pairValue m).2]
    unfold norm
    omega

theorem exceeds (k : ℤ) (hk : 0 < k) (b : Bool) (m : Memory) (N : ℕ) :
    ¬ fits (times k (atSite (finishAll (List.replicate N true) (finalRoom b m)))) N := by
  have lb : (N:ℤ) < 8^N := by
    induction N with
    | zero => norm_num
    | succ n ih => rw [pow_succ,Nat.cast_succ]; omega
  have lo := (mul_le_mul_of_nonneg_left (positiveStart k hk b m)
    (by positivity : (0:ℤ) ≤ 8^N)).trans (many k N (lastMode b m))
  rw [mul_one] at lo
  exact fun h => (lb.trans_le lo).not_ge ((leastRoom _ _).mp h).2.2

end Seeker.Cost
