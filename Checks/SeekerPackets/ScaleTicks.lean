import CostResult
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

/-- Only the joint field changes. Both link tables, the book and the marks stay fixed. -/
def rescale (n : Amp) {g : Ctx} (x : StQ g) : StQ g :=
  (((x.1.1.1,field n x.1.1.2),x.1.2),x.2)

theorem rotate (n : Amp) (r : ZMod 4) (x : Num4) :
    iPow r (num n x) = num n (iPow r x) := by
  have e (v : Num4) : iTurn (num n v) = num n (iTurn v) := by
    apply Num4.ext <;> simp [iTurn_apply,num,cmul] <;> ring
  exact (show ∀ t : ℕ, iTurn^[t] (num n x) = num n (iTurn^[t] x) from by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,e]) r.val

theorem relayScale (n : Amp) (v : Num4) : relay (num n v) = num n (relay v) := by
  apply Num4.ext <;> simp [relay,num,cmul] <;> ring

/-- Sib, OneWorldWords.tick_cmul. Reproved with the linked objects already in this build. -/
theorem through (n : Amp) (k : Fin 3) (L : V3 → ZMod 4) (F : V3 → Num4) :
    tickThrough k L (fun q => num n (F q)) = fun q => num n (tickThrough k L F q) := by
  funext p
  simp only [tickThrough,relayScale,rotate]
  rfl

theorem second (n : Amp) (k : Fin 3) (L : V3 → ZMod 4) (F : JField) :
    tickSecondThrough k L (field n F) = field n (tickSecondThrough k L F) := by
  funext p q
  exact Prod.ext (congrFun (through n k L (fun r => (F p r).1)) q)
    (congrFun (through n k L (fun r => (F p r).2)) q)

theorem exchange (n : Amp) (F : JField) :
    MarkPhase.transpose (field n F) = field n (MarkPhase.transpose F) := by
  funext p q
  rfl

theorem first (n : Amp) (k : Fin 3) (L : V3 → ZMod 4) (F : JField) :
    tickFirstThrough k L (field n F) = field n (tickFirstThrough k L F) := by
  change MarkPhase.transpose (tickSecondThrough k L (MarkPhase.transpose (field n F))) =
    field n (MarkPhase.transpose (tickSecondThrough k L (MarkPhase.transpose F)))
  rw [exchange,second,exchange]

end Seeker.LinkedScale
