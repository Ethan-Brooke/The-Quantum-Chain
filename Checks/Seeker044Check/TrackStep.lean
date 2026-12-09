import MatchDecision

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
namespace Seeker.ReturnForm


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
open Seeker.CoreTest Seeker.ClosureTest

def front (v : Num4) : ℂ := v.r + v.x * Complex.I
def backC (v : Num4) : ℂ := v.y + v.z * Complex.I
def ph (k : ZMod 4) : ℂ := Complex.I ^ k.val

theorem phaseParts (n : ZMod 4) (v : Num4) :
    front (iPow n v) = ph n * front v ∧ backC (iPow n v) = ph n * backC v := by
  suffices h : ∀ k : ℕ, front (iTurn^[k] v) = Complex.I^k * front v ∧
      backC (iTurn^[k] v) = Complex.I^k * backC v from h n.val
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have f (w : Num4) : front (iTurn w) = Complex.I * front w ∧
        backC (iTurn w) = Complex.I * backC w := by
      rw [iTurn_apply]
      constructor <;> apply Complex.ext <;> simp [front,backC]
    rw [Function.iterate_succ_apply', (f _).1,(f _).2,ih.1,ih.2,pow_succ']
    simp only [mul_assoc,and_self]

theorem phaseAdd (j k : ZMod 4) : ph (j + k) = ph j * ph k := by
  have e := (phaseParts (j+k) APFBridge.e1).1
  rw [APFSib.Links.iPow_add,(phaseParts _ _).1,(phaseParts _ _).1] at e
  simpa [front,APFBridge.e1] using e.symm

open MarkGrid (ahead behind)
theorem goF (L : LinksQ) (k : Fin 3) (F : Field) (p : V3) :
    front (hop L k F p) = ph (L k (behind k p)) *
      (front (F (behind k p)) + Complex.I * backC (F (behind k p))) := by
  change front (iPow (L k (behind k p)) (relay (F (behind k p)))) = _
  rw [(phaseParts _ _).1]
  congr 1
  apply Complex.ext <;> simp [relay,front,backC,sub_eq_add_neg]

theorem goB (L : LinksQ) (k : Fin 3) (F : Field) (p : V3) :
    backC (hop L k F p) = ph (-L k p) *
      (front (F (ahead k p)) - Complex.I * backC (F (ahead k p))) := by
  change backC (iPow (-L k p) (relay (F (ahead k p)))) = _
  rw [(phaseParts _ _).2]
  congr 1
  apply Complex.ext <;> simp [relay,front,backC,sub_eq_add_neg]

end Seeker.ReturnForm
