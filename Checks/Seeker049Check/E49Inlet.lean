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

open APFPaper6.TwoWays (pairOf)

def inlet49 (m : Memory) (b : Bool) (q : Num4) : Room :=
  (((fun _ => false),onlyAtJ site site (pairOf (a44 b) q)),m)

theorem start49 (m : Memory) (b : Bool) :
    inlet49 m b (b44 b) = start site b m := by cases b <;> rfl

theorem top49 (b : Bool) (q : Num4) : (pairOf (a44 b) q).1 = q := by
  cases b <;> apply Num4.ext <;> simp [a44,pairOf,cmul]

theorem free49 (m : Memory) (b : Bool) (q : Num4) :
    Executes stepQO Coupling.motion (seat T (inlet49 m b q)) (seat T (cutQ T (inlet49 m b q))) ∧
    charge Coupling.motion = ∅ ∧
    ((cutQ T (inlet49 m b q)).1.2 site site).1 = atHome T q := by
  refine ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
           _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,Coupling.cost.1,?_⟩
  change (twiceQ T (onlyAtJ site site (pairOf (a44 b) q)) site site).1 = _
  simp only [bothRows,top49]

theorem productScale49 (C : NNReal) (m : Memory) (b : Bool) (n : Amp)
    (nz : n ≠ (0,0)) (q : Num4) :
    InClassQO C gTwo (seat T (inlet49 m b (num n q))) =
    InClassQO C gTwo (seat T (inlet49 m b q)) := by
  have f : pairOf (a44 b) (num n q) = joint n (pairOf (a44 b) q) := by
    apply Prod.ext <;> apply Num4.ext <;> simp [pairOf,joint,num,cmul] <;> ring
  have e : seat T (inlet49 m b (num n q)) = rescale n (seat T (inlet49 m b q)) := by
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
    change onlyAtJ site site (pairOf (a44 b) (num n q)) = field n (onlyAtJ site site (pairOf (a44 b) q))
    rw [f,CornerScalar.localized]
  rw [e,LinkedScale.profile C n nz]

theorem inletZero49 (C : NNReal) (m : Memory) (b : Bool) (q : Num4) :
    InClassQO C gTwo (seat T (inlet49 m b q)) ⟨gTwo,trySide true⟩ ↔ q ≠ blank43 := by
  rw [sideIffQ]
  change openFirstAt site true (onlyAtJ site site (pairOf (a44 b) q)) ↔ _
  constructor
  · rintro ⟨p,h⟩
    by_cases e : p = site
    · subst p
      simpa [onlyAtJ,TwoWays.firstOpen,top49,blank43] using h
    · simp [onlyAtJ,e,TwoWays.firstOpen,zeroJ] at h
  · intro h
    exact ⟨site,by simpa [onlyAtJ,TwoWays.firstOpen,top49,blank43] using h⟩

theorem inletWeight49 (C : NNReal) (m : Memory) (b : Bool) :
    let q := b44 b
    let r := num (2,0) q
    InClassQO C gTwo (seat T (inlet49 m b r)) = InClassQO C gTwo (seat T (start site b m)) ∧
    TurnRule3.weight q = 2 ∧ TurnRule3.weight r = 8 ∧
    TurnRule3.weight (atHome T q) ≠ TurnRule3.weight (atHome T r) := by
  intro q r
  refine ⟨(productScale49 C m b (2,0) (by decide) q).trans (by rw [← start49]),?_⟩
  rw [site49,site49]
  unfold r q
  cases b <;> decide

theorem trail49 (b : Bool) (k : ℕ) :
    tickSecondThrough (axis42 k + 1) (T (axis42 k + 1)) (image44 b 0 k (1,0)) =
      image44 b 0 (k+1) (1,0) := by
  simp only [image44,base44,LinkedScale.second,prodRight44]
  rfl

theorem spread49 (b : Bool) (m : Memory) :
    (cutQ T (start site b m)).1.2 = image44 b 0 6 (1,0) ∧
    ∀ j : Joint2, (cutQ T (start site b m)).1.2 ≠ onlyAtJ site site j := by
  have go : (cutQ T (start site b m)).1.2 = image44 b 0 6 (1,0) := by
    change twiceQ T (onlyAtJ site site (rawJoint b)) = _
    rw [← init44]
    rw [← trail49 b 5,← trail49 b 4,← trail49 b 3,← trail49 b 2,← trail49 b 1,← trail49 b 0]
    rfl
  refine ⟨go,?_⟩
  intro j e
  obtain ⟨p,q,bright,_,far⟩ := (edgePair44 b 0 6 (1,0) (by decide)).2
  have ne : q ≠ site := by
    rintro rfl
    exact (by decide : height site ≠ 6) far
  apply bright
  rw [← go,e]
  simp [onlyAtJ,ne]

end Seeker.Carry049
