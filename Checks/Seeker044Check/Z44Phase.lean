import Z44Choice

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

def north44 : Field := MarkGrid.onlyAt plus44 ⟨1,0,0,0⟩
def south44 : Field := MarkGrid.onlyAt minus44 ⟨0,0,1,0⟩
def five44 (F : Field) := hop T 0 (hop T 2 (hop T 1 (hop T 0 (hop T 2 F))))
def amps44 (v : Num4) : Num4 := ⟨v.r-v.z,v.x+v.y,v.r+v.z,v.x-v.y⟩
def pos44 (v : Num4) : Amp := (v.r,v.x)
def neg44 (v : Num4) : Amp := (v.y,v.z)
def answer44 (v : Num4) : Amp := neg44 (five44 (mix v north44 south44) site)

theorem scatter44 (v : Num4) :
    hop T 1 (MarkGrid.onlyAt site v) = mix (amps44 v) north44 south44 := by
  funext q
  by_cases a : q = plus44
  · subst q
    change trueFrom (relay v) blank43 = opOn ⟨1,0,0,0⟩ blank43 (amps44 v)
    apply Num4.ext <;> simp [trueFrom,relay,opOn,amps44,cmul,nadd,blank43]
  by_cases d : q = minus44
  · subst q
    change trueFrom blank43 (relay v) = opOn blank43 ⟨0,0,1,0⟩ (amps44 v)
    apply Num4.ext <;> simp [trueFrom,relay,opOn,amps44,cmul,nadd,blank43]
  have e : MarkGrid.behind 1 q ≠ site := by
    cases q; simp [plus44,MarkGrid.behind,site] at a ⊢; omega
  have f : MarkGrid.ahead 1 q ≠ site := by
    cases q; simp [minus44,MarkGrid.ahead,site] at d ⊢; omega
  rw [voidHop43 1 _ q (by simp [MarkGrid.onlyAt,e,blank43]) (by simp [MarkGrid.onlyAt,f,blank43])]
  simp [mix,north44,south44,MarkGrid.onlyAt,a,d,opOn,cmul,nadd,blank43]

theorem columns44 :
    five44 north44 site = ⟨0,-2,0,2⟩ ∧ five44 south44 site = ⟨0,-2,2,0⟩ := ⟨rfl,rfl⟩

theorem recombine44 (v : Num4) :
    answer44 v = (2*(v.y-v.x),2*(v.r+v.z)) := by
  have h : five44 (mix v north44 south44) =
      mix v (five44 north44) (five44 south44) := by simp only [five44,mixHop]
  unfold answer44
  rw [h]
  unfold mix
  rw [columns44.1,columns44.2]
  apply Prod.ext <;> simp [neg44,opOn,cmul,nadd] <;> ring

theorem dark44 (v : Num4) :
    answer44 v = (0,0) ↔ pos44 v = GeometricPackets.quarter (neg44 v) := by
  rw [recombine44]
  simp only [pos44,neg44,GeometricPackets.quarter,Prod.mk.injEq]
  omega

end Seeker.Split044
