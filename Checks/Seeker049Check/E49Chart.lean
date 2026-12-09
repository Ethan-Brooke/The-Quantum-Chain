import Sib49Knock
import E49Scale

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
open Seeker.Cost
open Seeker.LinkedScale
namespace Seeker.Carry049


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

open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)

set_option maxHeartbeats 8200000
set_option maxRecDepth 64000

open Seeker.CommonFlight

open Seeker.SourceReach

open APFBridge
open APFOne.FirstPairRecord (rawJoint)
open PairedRead (roomOf kept observe)
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045 Seeker.Lift046 Seeker.Filter047 Seeker.Pull048

open APFPaper6.TwoWays (Joint2)
open APFSib.CarryingAndTheKnock (toC cm add4 det2)

/-- Unit coefficient on v, copy u, and fit the remaining complex coefficient. -/
def shear49 (k : Amp) (q : Num4) : Num4 :=
  ⟨q.y + k.1*q.r - k.2*q.x,q.z + k.1*q.x + k.2*q.r,q.r,q.x⟩

def chart49 (q : Num4) : Num4 := ⟨q.y+q.x,q.z-q.r,q.r,q.x⟩
def back49 (q : Num4) : Num4 := ⟨q.y,q.z,q.r-q.z,q.x+q.y⟩

theorem inverse49 (q : Num4) :
    back49 (chart49 q) = q ∧ chart49 (back49 q) = q := by
  constructor <;> apply Num4.ext <;> simp [chart49,back49]

theorem bridge49 (q : Num4) : chart49 (atHome T q) = next49 (chart49 q) := by
  rw [site49]
  apply Num4.ext <;> simp [chart49,next49] <;> ring

theorem forced49 (k : Amp) :
    (∀ q, shear49 k (atHome T q) = next49 (shear49 k q)) ↔ k = (0,-1) := by
  constructor
  · intro h
    have e := h ⟨1,0,0,0⟩
    rw [site49] at e
    simp [shear49,next49,Num4.ext_iff] at e
    apply Prod.ext <;> simp <;> omega
  · rintro rfl q
    have id : shear49 (0,-1) = chart49 := by
      funext x
      apply Num4.ext <;> simp [shear49,chart49]; ring
    rw [id,bridge49]

def sameWay49 (C : NNReal) (s : Room) (a b : Num4) :=
  same49 C s (chart49 a) (chart49 b)

theorem wayCarry49 (C : NNReal) (hc : 1 ≤ C) (s : Room) (a b : Num4)
    (h : sameWay49 C s a b) : sameWay49 C s (atHome T a) (atHome T b) := by
  unfold sameWay49
  rw [bridge49,bridge49]
  exact carry49 C hc s _ _ h

theorem wayKnock49 (C : NNReal) (s : Room) (q : Num4) :
    sameWay49 C s (iTurn q) q := by
  have e : chart49 (iTurn q) = iTurn (chart49 q) := by
    apply Num4.ext <;> simp [chart49,iTurn_apply]; ring
  unfold sameWay49
  rw [e]
  exact knock49 C s _

theorem wayRun49 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (s : Room) (q : Num4) (ne : q ≠ blank43) :
    serveT C hr hq T (put49 s (chart49 q)) ∧
    (finishAt T (put49 s (chart49 q))).1.2 =
      onlyAtJ site site (code49 (chart49 (atHome T q))) ∧
    charge Coupling.trial = keys ∧ calibration gTwo (charge Coupling.trial) = 3 := by
  have nz : chart49 q ≠ blank43 := by
    intro e
    apply ne
    rw [← (inverse49 q).1,e]
    rfl
  rw [bridge49]
  exact actual49 C hc hr hq s _ nz

theorem backComplex49 (a b : Num4) (c : ℂ) (e : toC a = cm c (toC b)) :
    toC (back49 a) = cm c (toC (back49 b)) := by
  have f (x : Num4) : toC (back49 x) = ((toC x).2,(toC x).1+Complex.I*(toC x).2) := by
    apply Prod.ext
    · rfl
    · simp [toC,back49]; ring_nf; simp [Complex.I_sq]; ring
  rw [f,f,e]
  apply Prod.ext <;> simp [cm]; ring

theorem sibWay49 (C : NNReal) (hc : 1 ≤ C) (s : Room) (h : multiple49 C s) :
    (∀ q, atHome T (iTurn q) = iTurn (atHome T q)) ∨
    (∀ q, atHome T (iTurn q) = iTurn (iTurn (iTurn (atHome T q)))) := by
  apply APFSib.CarryingAndTheKnock.a_carrying_of_B01s_objects_that_adds_goes_with_the_quarter_turn_up_to_the_hand
    (sameWay49 C s) (atHome T) (wayKnock49 C s) (wayCarry49 C hc s) _
    (fun a b => (add49 a b).1) span49.1
  intro a b same
  obtain ⟨c,e⟩ := h (chart49 a) (chart49 b) same
  exact ⟨c,by simpa only [(inverse49 _).1] using backComplex49 _ _ c e⟩

end Seeker.Carry049
