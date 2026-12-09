import MarkPhaseBoundary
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
namespace Seeker.Coupling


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

/-- The two settings use four nonzero oriented x edges each. -/
def face (b : Bool) : ℤ := if b then -1 else 1
def plate (b : Bool) : LinksQ := fun k p =>
  if k = 0 ∧ (p.z = 1 ∨ p.z = -1) then
    if p.x = -1 ∧ p.y = -face b then 3
    else if p.x = 0 ∧ p.y = face b then 1 else 0
  else 0

def passage (L : LinksQ) (F : JField) :=
  tickSecondThrough 0 (L 0) (tickSecondThrough 2 (L 2) (tickSecondThrough 1 (L 1) F))
def twiceQ (L : LinksQ) (F : JField) := passage L (passage L F)
def put (L : LinksQ) (s : Room) : StQ gTwo := ((s.1,(fun _ _ => 0),L),s.2)
def cutQ (L : LinksQ) (s : Room) : Room := shiftGrid s (twiceQ L s.1.2)
def source (a : Bool) := onlyAtJ site site (FirstPairRecord.rawJoint a)
def strength : Amp := (4,-4)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem table (b a : Bool) :
    twiceQ (plate b) (source a) site site =
      if b = a then CornerScalar.joint strength (FirstPairRecord.rawJoint a) else zeroJ := by
  cases b <;> cases a <;> rfl

theorem retained (b a : Bool) (m : Memory) :
    gainPair false ((cutQ (plate b) (start site a m)).1.2 site site) =
      if b = a then CornerScalar.joint strength TwoWays.singlet else zeroJ := by
  change gainPair false (twiceQ _ (source a) site site) = _
  rw [table]
  split
  · rw [CornerScalar.project,(FirstPairRecord.genuine_formation a).2.2.1]
  · rfl

theorem opens (b a : Bool) (m : Memory) :
    runs (writer site) (cutQ (plate b) (start site a m)) ↔ b = a := by
  change gainPair false ((cutQ (plate b) (start site a m)).1.2 site site) ≠ zeroJ ↔ _
  rw [retained]
  split
  · exact iff_of_true (by decide) (by assumption)
  · exact iff_of_false (fun h => h rfl) (by assumption)

def three : Word Fr gTwo gTwo :=
  .cons (.grid _ (.tick2 (0,0))) (.cons (.grid _ (.tick2 (0,1)))
    (.cons (.grid _ (.tick2 (0,2))) (.nil _)))
def motion := three.append three
def trial := motion.append (writeServe site)

theorem motionRun (L : LinksQ) (s : Room) :
    Executes stepQO motion (put L s) (put L (cutQ L s)) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
   _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem cost : charge motion = ∅ ∧ charge trial = keys ∧ calibration gTwo (charge trial) = 3 := by
  have f : charge motion = ∅ := by
    simp [motion,three,charge,Word.append,keptByFragments,keptFrag,TiedGrid.kf]
  have e : charge trial = keys := by
    rw [trial,charge_append,f,Finset.empty_union]
    exact bill_at_every_phase 0 site
  refine ⟨f,e,?_⟩
  rw [e]
  exact ServingMotion.exact_bill site

end Seeker.Coupling
