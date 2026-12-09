import B46First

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
namespace Seeker.Filter047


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045 Seeker.Lift046

open APFPaper6.TwoWays (Joint2)
abbrev Pair47 := Amp × Amp
def rem47 (x : Amp) : Amp := (x.1 % 8,x.2 % 8)
def trim47 (u : Pair47) : Pair47 := (rem47 u.1,rem47 u.2)
def dot47 (f z : Pair47) := mul42 f.1 z.1 + mul42 f.2 z.2
def vec47 (x : Joint2) : Pair47 := (upper39 x,lower39 x)
def times47 (a : Amp) (x : Pair47) : Pair47 := (mul42 a x.1,mul42 a x.2)

def turns47 : List Amp := [(0,7),(1,7),(2,0),(2,2),(0,4),(4,4),(0,0)]
def rays47 : List Pair47 :=
  [((0,0),(1,0)),((7,1),(1,0))] ++ turns47.map (fun x => ((1,0),x))
def rows47 : List Pair47 :=
  [((1,0),(2,6)),((1,0),(4,6)),((1,0),(6,2)),
   ((6,2),(1,0)),((4,6),(1,0)),((2,6),(1,0))]

theorem check47 : ∀ f ∈ rows47, ∀ z ∈ rays47, rem47 (dot47 f z) ≠ (0,0) := by
  decide +kernel

theorem remMul47 (x y : Amp) :
    rem47 (mul42 (rem47 x) (rem47 y)) = rem47 (mul42 x y) := by
  apply Prod.ext <;> simp only [mul42,rem47]
  · rw [Int.sub_emod,Int.mul_emod,Int.mul_emod]
    simp only [Int.emod_emod]
    rw [← Int.mul_emod,← Int.mul_emod,← Int.sub_emod]
  · rw [Int.add_emod,Int.mul_emod,Int.mul_emod]
    simp only [Int.emod_emod]
    rw [← Int.mul_emod,← Int.mul_emod,← Int.add_emod]

theorem remAdd47 (x y : Amp) :
    rem47 (rem47 x + rem47 y) = rem47 (x+y) := by
  apply Prod.ext <;> simp only [rem47,Prod.fst_add,Prod.snd_add] <;> exact (Int.add_emod _ _ _).symm

theorem avoid47 {f z : Pair47} (a : trim47 f ∈ rows47) (b : trim47 z ∈ rays47) :
    dot47 f z ≠ (0,0) := by
  intro eq
  apply check47 _ a _ b
  unfold trim47 dot47
  dsimp only
  rw [← remAdd47,remMul47,remMul47,remAdd47]
  change rem47 (dot47 f z) = _
  rw [eq]; rfl

def spin47 : ℕ → Amp
  | 0 => (0,-1)
  | n+1 => mul42 (1,1) (spin47 n)

theorem list47 (n : ℕ) : rem47 (spin47 n) ∈ turns47 := by
  have next : ∀ z ∈ turns47, rem47 (mul42 (1,1) z) ∈ turns47 := by decide +kernel
  induction n with
  | zero => decide
  | succ n ih =>
    rw [spin47,← remMul47]
    exact next _ ih

theorem ratio47 (m : Memory) (n : ℕ) :
    lower39 (returned m true (n+1)) =
      mul42 (upper39 (returned m true (n+1))) (spin47 n) := by
  induction n with
  | zero => rw [second39]; rfl
  | succ n ih =>
    rw [retry39 m true (n+1),spin47]
    have h (j : Joint2) (z : Amp) (e : lower39 j = mul42 (upper39 j) z) :
        lower39 (advance39 j) = mul42 (upper39 (advance39 j)) (mul42 (1,1) z) := by
      simp only [lower39,upper39,mul42,Prod.mk.injEq] at e
      apply Prod.ext <;> simp [lower39,upper39,mul42,advance39,FieldNetwork.opposed,e.1,e.2] <;> ring
    exact h _ _ ih

end Seeker.Filter047
