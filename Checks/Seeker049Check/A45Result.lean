import A45History
import A45Choice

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

open Seeker.CoreTest (Pick Snapshot Block follows)

theorem feedback45 (C : NNReal) (hq : RespectsQ C) (m : Memory) (n : ℕ)
    (k : Pick) (ws vs : List Block) (past : List Snapshot) (x y : StQ gTwo)
    (r : follows k past (finish45 m false n) ws x)
    (s : follows k past (finish45 m true n) vs y) (len : ws.length = vs.length) :
    ws = vs ∧ memoryEq x y ∧ view45 C hq x = view45 C hq y := by
  obtain ⟨e,h⟩ := track45 k ws vs (mem45 m n) r s len
  exact ⟨e,h,equal45 C hq h⟩

theorem decision45 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (n : ℕ) (a b : Bool) :
    (adaptive45 C (finish45 m a n) (finish45 m b n) ↔
      break42 (returned m a n) (returned m b n)) ∧
    (adaptive45 C (finish45 m a n) (finish45 m b n) ↔
      serviced42 C hr hq (stage m a (n+1)) (stage m b (n+1))) := by
  have mem : memoryEq (finish45 m a n) (finish45 m b n) :=
    memoryRun (Tube038.times (n+1)) (x := loadAt T T a m) (y := loadAt T T b m)
      ⟨rfl,rfl⟩ (every C hc hr hq T m a (n+1)).1 (every C hc hr hq T m b (n+1)).1
  obtain ⟨r,s⟩ := criterion42 C hc hr hq (stage m a (n+1)) (stage m b (n+1))
    mem (keptGrid m a n) (keptGrid m b n) (occupied45 m a n) (occupied45 m b n)
  have e : adaptive45 C (finish45 m a n) (finish45 m b n) ↔
      break42 (returned m a n) (returned m b n) :=
    ⟨fun h => r.mp (flatten45 C _ _ mem h),fun h => constant45 C hr hq _ _ (s.mp h)⟩
  exact ⟨e,e.trans s⟩

end Seeker.Reuse045
