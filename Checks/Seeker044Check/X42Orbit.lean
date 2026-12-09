import X42Box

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
namespace Seeker.Kernel042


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041

open APFPaper6.TwoWays (Joint2)
def axis42 : ℕ → Fin 3
  | 0 => 0
  | n+1 => axis42 n + 1

def fly42 (F : Field) : ℕ → Field
  | 0 => F
  | n+1 => hop T (axis42 n + 1) (fly42 F n)

def up42 := fly42 Seeker.Return.north
def down42 := fly42 Seeker.Return.south
def motion42 (i k : ℕ) (j : Joint2) :=
  echo42 j (up42 i) (down42 i) (up42 k) (down42 k)
def back42 (i k : ℕ) (j : Joint2) := seed42 (motion42 i k j site site)

theorem begins42 (j : Joint2) : motion42 0 0 j = onlyAtJ site site (seed42 j) := initial42 j
theorem one42 (i k : ℕ) (j : Joint2) :
    tickFirstThrough (axis42 i + 1) (T (axis42 i + 1)) (motion42 i k j) =
      motion42 (i+1) k j := left42 _ _ _ _ _ _
theorem two42 (i k : ℕ) (j : Joint2) :
    tickSecondThrough (axis42 k + 1) (T (axis42 k + 1)) (motion42 i k j) =
      motion42 i (k+1) j := right42 _ _ _ _ _ _

def live42 (j : Joint2) := seed42 j = j ∧ j ≠ zeroJ

/-- The states immediately after a common write, starting at the given finishes. -/
inductive chain42 (A B : Joint2) : Joint2 → Joint2 → Prop
  | start : live42 A → live42 B → chain42 A B A B
  | step {j l : Joint2} (i k : ℕ) : chain42 A B j l →
      axis42 i = 0 → axis42 k = 0 →
      back42 i k j ≠ zeroJ → back42 i k l ≠ zeroJ →
      chain42 A B (back42 i k j) (back42 i k l)

theorem occupied42 {A B j l : Joint2} (e : chain42 A B j l) :
    live42 j ∧ live42 l := by
  cases e with
  | start a b => exact ⟨a,b⟩
  | step _ _ _ _ _ a b => exact ⟨⟨rfl,a⟩,⟨rfl,b⟩⟩

def break42 (A B : Joint2) : Prop :=
  ∃ j l i k, chain42 A B j l ∧ axis42 i = 0 ∧ axis42 k = 0 ∧
    back42 i k j ≠ zeroJ ∧ back42 i k l = zeroJ

def aligned42 (A B : Joint2) (c : GCtx) (x y : Quarter.SQ) : Prop :=
  x.1.1 = y.1.1 ∧ x.2 = (T,T) ∧ y.2 = (T,T) ∧
  ∃ j l i k, chain42 A B j l ∧ c.1 = axis42 i ∧ c.2 = axis42 k ∧
    x.1.2 = motion42 i k j ∧ y.1.2 = motion42 i k l

theorem restart42 (A B : Joint2) {j l : Joint2} (ch : chain42 A B j l)
    (x y : Quarter.SQ) (book : x.1.1 = y.1.1) (tx : x.2 = (T,T)) (ty : y.2 = (T,T))
    (a : x.1.2 = onlyAtJ site site j) (b : y.1.2 = onlyAtJ site site l) :
    aligned42 A B (0,0) x y := by
  refine ⟨book,tx,ty,j,l,0,0,ch,rfl,rfl,?_,?_⟩
  · rw [begins42,(occupied42 ch).1.1,a]
  · rw [begins42,(occupied42 ch).2.1,b]

end Seeker.Kernel042
