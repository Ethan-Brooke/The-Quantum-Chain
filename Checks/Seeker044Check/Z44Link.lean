import Z44Phase
import Z44Serve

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

def firstLine44 (F : JField) : Field := fun q => (F site q).1

theorem splitLine44 (b : Bool) (m : Memory) :
    firstLine44 (split44 b m).1.1.2 = mix (amps44 (b44 b)) north44 south44 := by
  have h : firstLine44 (source b) = MarkGrid.onlyAt site (b44 b) := by
    funext q
    by_cases n : q = site
    · subst q; cases b <;> rfl
    · simp [firstLine44,Coupling.source,onlyAtJ,MarkGrid.onlyAt,n,zeroJ]
  change hop T 1 (firstLine44 (source b)) = _
  rw [h,scatter44]

def fromPlus44 (F : JField) := pos44 (firstLine44 F plus44)
def fromMinus44 (F : JField) := neg44 (firstLine44 F minus44)
def firstOut44 (b : Bool) (m : Memory) := (finishAt T (start site b m)).1.2 site site

theorem observed44 (b : Bool) (m : Memory) :
    let v := amps44 (b44 b)
    let F := (split44 b m).1.1.2
    fromPlus44 F = pos44 v ∧ fromMinus44 F = neg44 v ∧
    upper39 (firstOut44 b m) = answer44 v ∧
    lower39 (firstOut44 b m) = (0,4) := by
  intro v F
  have r : firstOut44 b m = proj T (start site b m) := by
    unfold firstOut44
    rw [(finishData _ _).1]
    simp [onlyAtJ]
  rw [r]
  refine ⟨?_,?_,?_,?_⟩
  · change fromPlus44 (tickSecondThrough 1 (T 1) (source b)) = _
    cases b <;> rfl
  · change fromMinus44 (tickSecondThrough 1 (T 1) (source b)) = _
    cases b <;> rfl
  · change neg44 (five44 (firstLine44 (split44 b m).1.1.2) site) = _
    rw [splitLine44]
    rfl
  · rw [firstT]; cases b <;> rfl

theorem native44 (b : Bool) (m : Memory) :
    let F := (split44 b m).1.1.2
    let u := fromPlus44 F
    let v := fromMinus44 F
    let j := firstOut44 b m
    u ≠ (0,0) ∧ v ≠ (0,0) ∧
    u = (if b then -GeometricPackets.quarter v else GeometricPackets.quarter v) ∧
    (upper39 j = (0,0) ↔ u = GeometricPackets.quarter v) ∧
    (upper39 j = (0,0) ↔ b = false) ∧
    lower39 j = (0,4) ∧ (finishAt T (start site b m)).1.1 (pairKey site) = true := by
  dsimp only
  obtain ⟨p,q,r,l⟩ := observed44 b m
  rw [p,q,r,dark44,l]
  refine ⟨?_,?_,?_,Iff.rfl,?_,rfl,(finishData _ _).2⟩ <;> cases b <;> decide

theorem home44 (b : Bool) (m : Memory) :
    (seat T (armed44 b m)).1.1.2 = twist44 (at44 site) (loadAt T T b m).1.1.2 ∧
    realize44 (loadAt T T b m) (at44 site) := by
  have all : ∀ p q, (loadAt T T b m).1.1.2 p q ≠ zeroJ → at44 site p q = true := by
    intro p q nz
    by_cases e : q = site
    · simp [at44,e]
    · exact False.elim (nz (by change onlyAtJ site site (rawJoint b) p q = _; simp [onlyAtJ,e]))
  constructor
  · rw [plain44 _ _ true all,global41]
    rfl
  · have h := before44 b m (.nil _) (y:=loadAt T T b m) rfl
    exact (classify44 b h (fun _ => rfl) _).mpr ⟨true,all⟩

def remaining44 : Word Fr branch44 gTwo :=
  .cons (.grid _ (.tick2 (0,1))) (.cons (.grid _ (.tick2 (0,2)))
    (Coupling.three.append (writeServe site)))

theorem sameTrial44 (C : NNReal) (hc : 1 ≤ C) (m : Memory) (b : Bool) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    let F := (split44 b m).1.1.2
    let z := seat T (finishAt T (start site b m))
    Coupling.trial = .cons step44 remaining44 ∧
    stepQO gTwo branch44 step44 (loadAt T T b m) (split44 b m) ∧
    blankBook44 (split44 b m) ∧ Executes stepQO remaining44 (split44 b m) z ∧
    serveT C hr hq T (start site b m) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    charge Coupling.trial = keys ∧ calibration gTwo (charge Coupling.trial) = 3 ∧
    (upper39 (z.1.1.2 site site) = (0,0) ↔
      fromPlus44 F = GeometricPackets.quarter (fromMinus44 F)) ∧
    lower39 (z.1.1.2 site site) = (0,4) ∧ z.1.1.1 (pairKey site) = true := by
  intro hr hq F z
  have svc := original C hc hr hq T _ (firstReady m b).1
  have run : Executes stepQO (.cons step44 remaining44) (loadAt T T b m) z := svc.1
  obtain ⟨_,⟨_,rfl⟩,tail⟩ := run
  obtain ⟨_,_,_,iff,_,lo,written⟩ := native44 b m
  exact ⟨rfl,⟨trivial,rfl⟩,fun _ => rfl,tail,svc,(exactTask C hr).1,
    (fixedFamily C hc hr hq m).2.1,Coupling.cost.2.1,Coupling.cost.2.2,iff,lo,written⟩

end Seeker.Split044
