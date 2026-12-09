import V41Tail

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
namespace Seeker.Round041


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039

def left3 (F : JField) :=
  tickFirstThrough 0 (T 0) (tickFirstThrough 2 (T 2) (tickFirstThrough 1 (T 1) F))
def left6 (F : JField) := left3 (left3 F)
def arrive41 (F : JField) := twiceQ T (twiceQ T (left6 F))
def select41 (F : JField) := gainPair false (arrive41 F site site)

def at6 (j : TwoWays.Joint2) :=
  swapJ (atHome T (swapJ j).1,atHome T (swapJ j).2)

theorem row41 (F G : JField) (p : V3) (h : F p = G p) :
    twiceQ T F p = twiceQ T G p := by
  have one (k : Fin 3) (A B : JField) (a : A p = B p) :
      tickSecondThrough k (T k) A p = tickSecondThrough k (T k) B p := by
    funext r
    simp only [tickSecondThrough,a]
  have triple (A B : JField) (a : A p = B p) : passage T A p = passage T B p :=
    one 0 _ _ (one 2 _ _ (one 1 _ _ a))
  exact triple _ _ (triple _ _ h)

theorem turned41 (F : JField) :
    left6 F = MarkPhase.transpose (twiceQ T (MarkPhase.transpose F)) := by
  have one (k : Fin 3) (A : JField) :
      tickFirstThrough k (T k) (MarkPhase.transpose A) =
        MarkPhase.transpose (tickSecondThrough k (T k) A) := rfl
  have two (A : JField) :
      left3 (MarkPhase.transpose A) = MarkPhase.transpose (passage T A) := by
    unfold left3
    rw [one,one,one]
    rfl
  have all (A : JField) :
      left6 (MarkPhase.transpose A) = MarkPhase.transpose (twiceQ T A) := by
    unfold left6
    rw [two,two]
    rfl
  exact all (MarkPhase.transpose F)

theorem leftSlice (j : TwoWays.Joint2) :
    left6 (onlyAtJ site site j) site = onlyAtJ site site (at6 j) site := by
  have e : MarkPhase.transpose (onlyAtJ site site j) = onlyAtJ site site (swapJ j) := by
    funext a b
    by_cases ha : a = site <;> by_cases hb : b = site <;>
      simp [MarkPhase.transpose,onlyAtJ,ha,hb,swapJ,zeroJ]
  rw [turned41,e]
  funext q
  change swapJ (twiceQ T (onlyAtJ site site (swapJ j)) q site) = _
  by_cases hq : q = site
  · subst q; rw [bothRows]; rfl
  · have z : (onlyAtJ site site (swapJ j)) q = (fun _ => zeroJ) := by
      funext r; simp [onlyAtJ,hq]
    have empty : twiceQ T (fun _ _ => zeroJ) q site = zeroJ := by rfl
    rw [row41 _ (fun _ _ => zeroJ) q z,empty]
    simp [onlyAtJ,hq,swapJ,zeroJ]

theorem mixReduce (j : TwoWays.Joint2) :
    select41 (onlyAtJ site site j) = tail41 (at6 j) := by
  have h := row41 _ _ site (leftSlice j)
  have a := row41 _ _ site h
  exact congrArg (fun f : V3 → TwoWays.Joint2 => gainPair false (f site)) a

def positive := FieldNetwork.opposed 0 16 16 0
def negative := FieldNetwork.opposed 0 (-16) 16 0
theorem entry41 :
    at6 positive = (⟨0,0,64,0⟩,⟨-32,-32,-32,32⟩) ∧
    at6 negative = (⟨0,0,-64,0⟩,⟨-32,-32,32,-32⟩) := ⟨rfl,rfl⟩

theorem fields41 (m : Memory) :
    select41 (stage m true 2).1.2 = resultP ∧
    select41 (negStage m 2).1.2 = resultN := by
  rw [keptGrid,negativeGrid,second39,mixReduce,mixReduce]
  change tail41 (at6 positive) = _ ∧ tail41 (at6 negative) = _
  rw [entry41.1,entry41.2]
  exact ⟨lastPos,lastNeg⟩


end Seeker.Round041
