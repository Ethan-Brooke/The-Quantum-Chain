import MarkPhaseOdd
import MarkPhaseSheet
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

theorem noMiddle (j : TwoWays.Joint2) (p q : V3) (hz : q.z = 0) :
    fly (onlyAtJ site site j) p q = zeroJ := by
  let F := onlyAtJ site site j
  let G : JField := fun _ _ => zeroJ
  have off : offPlane F G := by
    intro u v h
    have e : v ≠ site := by rintro rfl; exact h rfl
    simp [F,G,onlyAtJ,e]
  have t := throughPlane _ _ (carryY _ _ off) p
  let A := tickSecond 2 (tickSecond 1 F)
  let B := tickSecond 2 (tickSecond 1 G)
  have a : A p (MarkGrid.behind 0 q) = B p (MarkGrid.behind 0 q) := t _ hz
  have b : A p (MarkGrid.ahead 0 q) = B p (MarkGrid.ahead 0 q) := t _ hz
  change tickSecond 0 A p q = _
  simp only [tickSecond,MarkGrid.tickField,a,b]
  rfl

def reverseUpper (F : JField) : JField := fun p q =>
  if upper q then Signed.negJ (F p q) else F p q

theorem sectorSwitch (F : JField) (fixed : M F = F)
    (empty : ∀ p q : V3, q.z = 0 → F p q = zeroJ) :
    OddField (0,0) (reverseUpper F) := by
  change M (reverseUpper F) = _
  funext p q
  have e := congrFun (congrFun fixed p) q
  rw [atZero] at e ⊢
  have b : upper (reflect q) = decide (q.z < 0) := by simp [upper,reflect]
  have a : upper q = decide (0 < q.z) := rfl
  by_cases z : q.z = 0
  · have h : (reflect q).z = 0 := by simp [reflect,z]
    simp [reverseUpper,empty _ q z,empty _ _ h,zeroJ,Signed.negJ,Signed.negN,
      CornerScalar.field,CornerScalar.joint,CornerScalar.num,TwoWays.cmul]
  simp only [Prod.ext_iff,Num4.ext_iff] at e
  rcases lt_or_gt_of_ne z with l|l
  · have u : ¬ 0 < q.z := by omega
    apply Prod.ext <;> apply Num4.ext <;>
      simp [reverseUpper,b,a,l,u,Signed.negJ,Signed.negN,CornerScalar.field,CornerScalar.joint,
        CornerScalar.num,TwoWays.cmul] <;> omega
  · have u : ¬ q.z < 0 := by omega
    apply Prod.ext <;> apply Num4.ext <;>
      simp [reverseUpper,b,a,l,u,Signed.negJ,Signed.negN,CornerScalar.field,CornerScalar.joint,
        CornerScalar.num,TwoWays.cmul] <;> omega

theorem sheetOdd (s : Room) (live : Live s) :
    OddField (0,0) (linked sheet s.1.2) := by
  have fix : M s.1.2 = s.1.2 := flightFixed (liveFlight _ live)
  have eq : linked sheet s.1.2 = reverseUpper (fly s.1.2) :=
    funext fun p => funext fun q => sheetAction _ p q
  rw [eq]
  apply sectorSwitch
  · rw [← secondLap,fix]
  · obtain ⟨_,_,j,loc,_⟩ := live
    rw [loc]
    exact noMiddle j

theorem permanent (s : Room) (live : Live s) (w : Word Fr gTwo gTwo)
    {x y : Room} (field : x.1.2 = linked sheet s.1.2)
    (budget : charge w ⊆ keys) (go : Executes step w x y) :
    ¬ runs (writer site) y := by
  apply noRecovery w budget go
  rw [field]
  exact sheetOdd s live

end Seeker.MarkPhase
