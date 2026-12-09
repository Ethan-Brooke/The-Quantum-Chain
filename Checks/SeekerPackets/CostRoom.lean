import ReuseLoop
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

def norm (x y : ℤ) : ℤ := ↑(max x.natAbs y.natAbs)
def weightRow (u : Num4) := norm u.r u.x + norm u.y u.z
def space (j : TwoWays.Joint2) := weightRow j.1 + weightRow j.2
def costRow (n : Tally) := countOn true n + countOn false n
def places (n : JTally) := costRow (rowOf true n) + costRow (rowOf false n)
def fits (j : TwoWays.Joint2) (N : ℤ) : Prop :=
  ∃ n : JTally, (∀ w, 0 ≤ n w) ∧ numJ n = j ∧ places n ≤ N
def parity (u : Num4) : Prop := (u.r + u.x) % 2 = 0 ∧ (u.y + u.z) % 2 = 0

theorem expanded (h : Bool) (n : Tally) :
    countOn h n = n (h,false,false) + n (h,false,true) + n (h,true,false) + n (h,true,true) := by
  cases h <;> simp [countOn,sum_uway] <;> ring

theorem lowerPair (p q r s : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    norm (p+q-r-s) (p-q+r-s) ≤ p+q+r+s := by
  unfold norm
  omega

theorem rowBound (n : Tally) (hn : ∀ w, 0 ≤ n w) :
    parity (numT n) ∧ weightRow (numT n) ≤ costRow n := by
  simp only [parity,weightRow,costRow,expanded,numT_r,numT_x,numT_y,numT_z]
  exact ⟨by omega,add_le_add (lowerPair _ _ _ _ (hn _) (hn _) (hn _) (hn _))
    (lowerPair _ _ _ _ (hn _) (hn _) (hn _) (hn _))⟩

def counts (x y : ℤ) (i k : Bool) : ℤ :=
  if i then (if k then ↑((-(x+y)/2).toNat) else ↑((-(x-y)/2).toNat))
  else (if k then ↑(((x-y)/2).toNat) else ↑(((x+y)/2).toNat))

theorem countsExact (x y : ℤ) (h : (x+y)%2 = 0) :
    let p := counts x y false false
    let q := counts x y false true
    let r := counts x y true false
    let s := counts x y true true
    p+q-r-s = x ∧ p-q+r-s = y ∧ p+q+r+s = norm x y := by
  simp only [counts,norm,if_true,Bool.false_eq_true,if_false]
  omega

def rowLoad (u : Num4) : Tally := fun w =>
  if w.1 then counts u.r u.x w.2.1 w.2.2 else counts u.y u.z w.2.1 w.2.2

theorem exactRow (u : Num4) (hu : parity u) :
    (∀ w, 0 ≤ rowLoad u w) ∧ numT (rowLoad u) = u ∧ costRow (rowLoad u) = weightRow u := by
  have a := countsExact u.r u.x hu.1
  have b := countsExact u.y u.z hu.2
  refine ⟨?_,?_,?_⟩
  · rintro ⟨h,i,k⟩
    cases h <;> cases i <;> cases k <;> simp [rowLoad,counts]
  · rw [Num4.ext_iff,numT_r,numT_x,numT_y,numT_z]
    exact ⟨a.1,a.2.1,b.1,b.2.1⟩
  · rw [costRow,expanded,expanded]
    exact congrArg₂ (· + ·) a.2.2 b.2.2

theorem leastRoom (j : TwoWays.Joint2) (N : ℤ) :
    fits j N ↔ parity j.1 ∧ parity j.2 ∧ space j ≤ N := by
  constructor
  · rintro ⟨n,hn,rfl,le⟩
    have f (b : Bool) := rowBound (rowOf b n) (fun w => hn (b,w))
    exact ⟨(f true).1,(f false).1,(add_le_add (f true).2 (f false).2).trans le⟩
  · rintro ⟨h,k,le⟩
    obtain ⟨hx,ex,px⟩ := exactRow j.1 h
    obtain ⟨hy,ey,py⟩ := exactRow j.2 k
    refine ⟨fun w => if w.1 then rowLoad j.1 w.2 else rowLoad j.2 w.2,?_,?_,?_⟩
    · rintro ⟨b,w⟩
      cases b
      · exact hy w
      · exact hx w
    · exact Prod.ext ex ey
    · exact (congrArg₂ (· + ·) px py).trans_le le

end Seeker.Cost
