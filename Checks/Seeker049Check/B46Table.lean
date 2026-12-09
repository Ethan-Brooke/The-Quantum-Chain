import A45Price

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

abbrev M46 := (Amp × Amp) × (Amp × Amp)

def class46 (j : Fin 8) : M46 :=
  match j.val with
  | 0 => (((1,0),(0,0)),((0,0),(1,0)))
  | 1 => (((0,30),(0,0)),((1,1),(31,31)))
  | 2 => (((30,29),(30,2)),((0,29),(3,31)))
  | 3 => (((24,3),(6,2)),((0,3),(23,29)))
  | 4 => (((29,20),(8,8)),((0,28),(9,12)))
  | 5 => (((22,28),(0,16)),((21,9),(29,17)))
  | 6 => (((21,19),(30,18)),((8,23),(16,29)))
  | _ => (((10,23),(18,26)),((7,0),(4,12)))

def mod46 (a : Amp) : Amp := (a.1 % 32,a.2 % 32)

def reduce46 (x : M46) : M46 :=
  ((mod46 x.1.1,mod46 x.1.2),(mod46 x.2.1,mod46 x.2.2))

def d46 (x : M46) := mul42 x.1.1 x.2.2
def e46 (x : M46) := mul42 x.1.2 x.2.1
def compatible46 (x y : M46) :=
  mod46 (mul42 (d46 x) (d46 y)) = mod46 (mul42 (e46 x) (e46 y))

theorem table46 : ∀ i k : Fin 8, ¬ compatible46 (class46 i) (class46 k) := by
  unfold compatible46
  decide +kernel

theorem modMul46 (x y : Amp) :
    mod46 (mul42 (mod46 x) (mod46 y)) = mod46 (mul42 x y) := by
  apply Prod.ext <;> simp only [mul42,mod46]
  · rw [Int.sub_emod,Int.mul_emod,Int.mul_emod]
    simp only [Int.emod_emod]
    rw [← Int.mul_emod,← Int.mul_emod,← Int.sub_emod]
  · rw [Int.add_emod,Int.mul_emod,Int.mul_emod]
    simp only [Int.emod_emod]
    rw [← Int.mul_emod,← Int.mul_emod,← Int.add_emod]

theorem conflict46 (x y : M46) (i k : Fin 8)
    (a : reduce46 x = class46 i) (b : reduce46 y = class46 k) :
    mul42 (d46 x) (d46 y) ≠ mul42 (e46 x) (e46 y) := by
  intro eq
  apply table46 i k
  rw [← a,← b]
  unfold compatible46 d46 e46 reduce46
  dsimp only
  conv_lhs => rw [← modMul46,modMul46 x.1.1,modMul46 y.1.1,modMul46]
  conv_rhs => rw [← modMul46,modMul46 x.1.2,modMul46 y.1.2,modMul46]
  exact congrArg mod46 eq

end Seeker.Lift046
