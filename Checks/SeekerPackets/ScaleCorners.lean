import ScaleWords
import FieldContinuation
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
namespace Seeker.LinkedScale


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

/-- The two representatives share the book, the mark expressions and the links
    of their respective inputs. The only change is to the joint field. -/
def axis (b : Bool) (a d : ℤ) : JField :=
  if b then FieldNetwork.launch 0 0 a d else FieldNetwork.launch a d 0 0

def small (b : Bool) (s : Room) : Room := shiftGrid s (axis b 1 1)
def oneCorner (b : Bool) (s : Room) : Prop :=
  ∃ a d : ℤ, (a,d) ≠ (0,0) ∧ s.1.2 = axis b a d

theorem unitRoom (b : Bool) (s : Room) (N : ℤ) :
    fits (atSite (small b s)) N ↔ 1 ≤ N := by
  rw [leastRoom]
  have z : parity (atSite (small b s)).1 ∧ parity (atSite (small b s)).2 ∧
      space (atSite (small b s)) = 1 := by
    cases b
    · change parity (FieldNetwork.opposed 1 1 0 0).1 ∧ parity (FieldNetwork.opposed 1 1 0 0).2 ∧
        space (FieldNetwork.opposed 1 1 0 0) = 1
      unfold Cost.parity
      decide
    · change parity (FieldNetwork.opposed 0 0 1 1).1 ∧ parity (FieldNetwork.opposed 0 0 1 1).2 ∧
        space (FieldNetwork.opposed 0 0 1 1) = 1
      unfold Cost.parity
      decide
  rw [z.2.2]
  exact ⟨fun h => h.2.2,fun h => ⟨z.1,z.2.1,h⟩⟩

theorem cross (b : Bool) (a d : ℤ) :
    field (1,1) (axis b a d) = field (a,d) (axis b 1 1) := by
  cases b <;> simp only [axis,Bool.false_eq_true,if_false,if_true,FieldNetwork.launch,
    ← CornerScalar.localized] <;>
    simp [joint,FieldNetwork.opposed,num,cmul,add_comm]

theorem representative {b : Bool} {s : Room} (e : oneCorner b s)
    (U V : LinksQ) (C : NNReal) :
    let init := fun t : Room => (show StQ gTwo from ((t.1,U,V),t.2))
    InClassQO C gTwo (init s) = InClassQO C gTwo (init (small b s)) := by
  intro init
  obtain ⟨a,d,nz,shape⟩ := e
  have same : rescale (1,1) (init s) = rescale (a,d) (init (small b s)) := by
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
    change field (1,1) s.1.2 = field (a,d) (axis b 1 1)
    rw [shape,cross]
  exact (profile C (1,1) (by decide) (init s)).symm.trans
    ((congrArg (InClassQO C gTwo) same).trans (profile C (a,d) nz _))

theorem atEnd (m : Memory) (b : Bool) : oneCorner b (finalRoom b m) := by
  cases b
  · exact ⟨72,24,by decide,(pairValue m).1⟩
  · exact ⟨24,-24,by decide,(pairValue m).2⟩

theorem nextCorner {b : Bool} {s : Room} (e : oneCorner b s)
    (k : Bool) (ok : permit k b) : oneCorner b (leave k s) := by
  obtain ⟨a,d,nz,shape⟩ := e
  have non : a ≠ 0 ∨ d ≠ 0 := by
    by_cases h : a = 0
    · exact .inr (fun e => nz (Prod.ext h e))
    · exact .inl h
  cases b <;> cases k
  · simp [permit] at ok
  · exact ⟨-18*a+6*d,-6*a-18*d,by simp [Prod.ext_iff]; omega,longField s a d 0 0 shape⟩
  · exact ⟨-2*a+2*d,-2*a-2*d,by simp [Prod.ext_iff]; omega,shortField s 0 0 a d shape⟩
  · exact ⟨8*d,-8*a,by simp [Prod.ext_iff]; omega,longField s 0 0 a d shape⟩

theorem allCorners {b : Bool} {s : Room} (e : oneCorner b s) (bs : List Bool)
    (ok : accepts b bs) : oneCorner b (finishAll bs s) := by
  induction bs generalizing s with
  | nil => exact e
  | cons k ks ih =>
    exact ih (nextCorner e k (ok k (by simp))) (fun x hx => ok x (List.mem_cons_of_mem _ hx))

end Seeker.LinkedScale
