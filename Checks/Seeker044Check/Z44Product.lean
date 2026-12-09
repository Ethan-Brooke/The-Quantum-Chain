import Z44Edge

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
namespace Seeker.Split044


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043

open APFPaper6.TwoWays (Joint2 pairOf)
theorem nz44 (a : Amp) (nz : a ≠ (0,0)) (v : Num4) :
    num a v = blank43 ↔ v = blank43 := by
  constructor
  · intro h
    have e := nonzero42 a (v.r,v.x) nz (congrArg (fun w : Num4 => (w.r,w.x)) h)
    have f := nonzero42 a (v.y,v.z) nz (congrArg (fun w : Num4 => (w.y,w.z)) h)
    simp only [Prod.mk.injEq] at e f
    exact Num4.ext e.1 e.2 f.1 f.2
  · rintro rfl; simp [num,cmul,blank43]

theorem joint44 (a : Amp) (nz : a ≠ (0,0)) (j : Joint2) :
    joint a j = zeroJ ↔ j = zeroJ := by
  change (num a j.1,num a j.2) = (blank43,blank43) ↔ j = (blank43,blank43)
  simp only [Prod.ext_iff,nz44 a nz]

theorem pair44 (u v : Num4) :
    pairOf u v = zeroJ ↔ u = blank43 ∨ v = blank43 := by
  constructor
  · intro h
    by_cases d : v = blank43
    · exact Or.inr d
    left
    have f : (u.r,u.x) = (0,0) := by
      by_contra b
      exact d ((nz44 _ b v).mp (congrArg Prod.fst h))
    have g : (u.y,u.z) = (0,0) := by
      by_contra b
      exact d ((nz44 _ b v).mp (congrArg Prod.snd h))
    simp only [Prod.mk.injEq] at f g
    exact Num4.ext f.1 f.2 g.1 g.2
  · rintro (rfl|rfl) <;> simp [pairOf,cmul,blank43,zeroJ]

def a44 (b : Bool) : Num4 := if b then ⟨1,0,1,0⟩ else ⟨1,0,-1,0⟩
def b44 (b : Bool) : Num4 := if b then ⟨-1,0,1,0⟩ else ⟨1,0,1,0⟩
def run44 (v : Num4) := fly42 (MarkGrid.onlyAt site v)
def base44 (b : Bool) (i k : ℕ) := pairF (run44 (a44 b) i) (run44 (b44 b) k)
def image44 (b : Bool) (i k : ℕ) (s : Amp) := field s (base44 b i k)

theorem init44 (b : Bool) : image44 b 0 0 (1,0) = onlyAtJ site site (rawJoint b) := by
  funext p q
  by_cases f : p = site <;> by_cases g : q = site <;> cases b <;>
    simp [image44,field,joint,num,base44,pairF,run44,fly42,MarkGrid.onlyAt,onlyAtJ,
      a44,b44,rawJoint,pairOf,cmul,zeroJ,f,g]

theorem prodRight44 (k : Fin 3) (F G : Field) :
    tickSecondThrough k (T k) (pairF F G) = pairF F (hop T k G) := by
  funext p q
  exact Prod.ext (congrFun (LinkedScale.through ((F p).r,(F p).x) k (T k) G) q)
    (congrFun (LinkedScale.through ((F p).y,(F p).z) k (T k) G) q)

theorem trans44 (F G : Field) : MarkPhase.transpose (pairF F G) = pairF G F := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;> simp [MarkPhase.transpose,pairF,pairOf,swapJ,cmul] <;> ring

theorem prodLeft44 (k : Fin 3) (F G : Field) :
    tickFirstThrough k (T k) (pairF F G) = pairF (hop T k F) G := by
  change MarkPhase.transpose (tickSecondThrough k (T k) (MarkPhase.transpose (pairF F G))) = _
  rw [trans44,prodRight44,trans44]

theorem edgePair44 (b : Bool) (i k : ℕ) (s : Amp) (nz : s ≠ (0,0)) :
    (∀ p q, image44 b i k s p q ≠ zeroJ → height p ≤ i ∧ height q ≤ k) ∧
    ∃ p q, image44 b i k s p q ≠ zeroJ ∧ height p = i ∧ height q = k := by
  obtain ⟨u,p,hp,g⟩ := frontier44 (a44 b) (by cases b <;> unfold bright44 <;> decide) i
  obtain ⟨v,q,hq,h⟩ := frontier44 (b44 b) (by cases b <;> unfold bright44 <;> decide) k
  simp only [ne_eq,image44,field,joint44 s nz,base44,pairF,pair44,run44]
  constructor
  · intro x y a
    exact ⟨le_of_not_gt (fun e => a (.inl (u x e))),le_of_not_gt (fun e => a (.inr (v y e)))⟩
  · refine ⟨p,q,?_,hp,hq⟩
    rintro (e|e)
    · rw [e] at g; exact (by unfold bright44; decide : ¬ bright44 blank43) g
    · rw [e] at h; exact (by unfold bright44; decide : ¬ bright44 blank43) h

end Seeker.Split044
