import Z44Link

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
namespace Seeker.Reuse045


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044

def finish45 (m : Memory) (b : Bool) (n : ℕ) := seat T (stage m b (n+1))
def check45 := trySide true
def probe45 (n : ℕ) := (Tube038.times (n+1)).append check45

theorem upper45 (m : Memory) (b : Bool) (n : ℕ) :
    upper39 (returned m b n) = (0,0) ↔ b = false := by
  induction n with
  | zero => rw [first39]; cases b <;> decide
  | succ n ih =>
    rw [retry39,← ih]
    simp only [upper39,advance39,FieldNetwork.opposed,Prod.mk.injEq]
    omega

theorem use45 (C : NNReal) (m : Memory) (b : Bool) (n : ℕ) :
    InClassQO C gTwo (finish45 m b n) ⟨gTwo,check45⟩ ↔ b = true := by
  rw [check45,sideIffQ]
  change openFirstAt site true (stage m b (n+1)).1.2 ↔ _
  rw [keptGrid]
  have row : (returned m b n).1 = blank43 ↔ b = false := by
    rw [← upper45 m b n]
    unfold Fixed039.returned proj
    simp [gainPair,upper39,blank43,Num4.ext_iff]
  constructor
  · rintro ⟨q,h⟩
    by_cases e : q = site
    · subst q
      have f : b ≠ false := by
        intro r
        exact h (by simp [onlyAtJ,row.mpr r,blank43])
      cases b <;> simp_all
    · simp [onlyAtJ,e,TwoWays.firstOpen,zeroJ] at h
  · intro f
    refine ⟨site,?_⟩
    change (onlyAtJ site site (returned m b n) site site).1 ≠ blank43
    simpa only [onlyAtJ,if_true,true_and,ne_eq,row] using (show b ≠ false by simp [f])

theorem phase45 (C : NNReal) (m : Memory) (b : Bool) (n : ℕ) :
    let F := (split44 b m).1.1.2
    (¬ InClassQO C gTwo (finish45 m b n) ⟨gTwo,check45⟩) ↔
      fromPlus44 F = GeometricPackets.quarter (fromMinus44 F) := by
  intro F
  obtain ⟨_,_,_,a,d,_,_⟩ := native44 b m
  rw [use45]
  exact (show (¬ b = true) ↔ b = false by cases b <;> decide).trans (d.symm.trans a)

theorem physical45 (C : NNReal) (m : Memory) (n : ℕ) :
    APFB01.physicalClass (InClassQO C gTwo) (finish45 m false n) ≠
    APFB01.physicalClass (InClassQO C gTwo) (finish45 m true n) := by
  intro eq
  have e : InClassQO C gTwo (finish45 m false n) = InClassQO C gTwo (finish45 m true n) :=
    congrArg (Quot.lift (InClassQO C gTwo) (fun _ _ k => k)) eq
  have h := (use45 C m true n).mpr rfl
  rw [← e,use45] at h
  contradiction

end Seeker.Reuse045
