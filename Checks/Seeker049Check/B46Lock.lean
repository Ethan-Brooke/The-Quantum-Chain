import B46Line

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
namespace Seeker.Lift046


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045

open APFPaper6.TwoWays (Joint2)

theorem locked46 (C : NNReal) (x y : Joint2) (a : live42 x) (b : live42 y)
    (line : wedge46 x y = (0,0)) (s t : Room)
    (mem : memoryEq (seat T s) (seat T t))
    (f : s.1.2 = onlyAtJ site site x) (g : t.1.2 = onlyAtJ site site y) :
    InClassQO C gTwo (seat T s) = InClassQO C gTwo (seat T t) ∧
    APFB01.physicalClass (InClassQO C gTwo) (seat T s) =
      APFB01.physicalClass (InClassQO C gTwo) (seat T t) := by
  obtain ⟨u,v,hu,hv,same⟩ := common46 x y a b line
  have eq : rescale u (seat T s) = rescale v (seat T t) := by
    refine Prod.ext (Prod.ext (Prod.ext mem.1 ?_) rfl) mem.2
    change field u s.1.2 = field v t.1.2
    rw [f,g,← CornerScalar.localized,← CornerScalar.localized,same]
  have h := (LinkedScale.profile C u hu (seat T s)).symm.trans
    ((congrArg (InClassQO C gTwo) eq).trans (LinkedScale.profile C v hv (seat T t)))
  exact ⟨h,Quot.sound h⟩

theorem lost46 (C : NNReal) (i k : ℕ) (x y : Joint2)
    (sing : det42 (mat42 i k) = (0,0))
    (a : back42 i k x ≠ zeroJ) (b : back42 i k y ≠ zeroJ)
    (s t : Room) (mem : memoryEq (seat T s) (seat T t))
    (f : s.1.2 = onlyAtJ site site (back42 i k x))
    (g : t.1.2 = onlyAtJ site site (back42 i k y)) :
    InClassQO C gTwo (seat T s) = InClassQO C gTwo (seat T t) :=
  (locked46 C _ _ ⟨rfl,a⟩ ⟨rfl,b⟩ (fullLoss46 i k x y sing) s t mem f g).1

theorem needsTwo46 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (x y : Joint2) (a : live42 x) (b : live42 y) (br : break42 x y) :
    wedge46 x y ≠ (0,0) := by
  let room (z : Joint2) : Room := (((fun _ => false),onlyAtJ site site z),m)
  have mem : memoryEq (seat T (room x)) (seat T (room y)) := ⟨rfl,rfl⟩
  intro line
  have eq := (locked46 C x y a b line (room x) (room y) mem rfl rfl).1
  obtain ⟨h,w,_,yes,no⟩ :=
    (criterion42 C hc hr hq (room x) (room y) mem rfl rfl a b).1.mpr br
  exact no (eq ▸ yes)

end Seeker.Lift046
