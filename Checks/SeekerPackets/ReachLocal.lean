import ReachWord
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
namespace Seeker.SourceReach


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

set_option maxHeartbeats 2400000
set_option maxRecDepth 64000

open Seeker.CommonFlight

def nilRow : Num4 := ⟨0,0,0,0⟩
def solo (j : TwoWays.Joint2) := j.1 = nilRow ∧ j.2 ≠ nilRow
def vacant (x : StQ gTwo) := ∀ k, x.1.1.1 k = false

theorem relation {b : Bool} {y : StQ gTwo} (sym : symmetric b y) (q : V3) :
    (y.1.1.2 site q).2 = num (sgn b) (y.1.1.2 site q).1 := by
  have e := congrFun (congrFun sym.2 site) q
  rw [rowTable] at e
  exact congrArg Prod.fst e

theorem paired {b : Bool} {y : StQ gTwo} (sym : symmetric b y) (q : V3) :
    (y.1.1.2 site q).1 = nilRow ↔ (y.1.1.2 site q).2 = nilRow := by
  rw [relation sym q]
  cases b <;> simp [sgn,num,cmul,nilRow,Num4.ext_iff]

theorem notSolo {b : Bool} {y : StQ gTwo} (sym : symmetric b y) (q : V3) :
    ¬ solo (y.1.1.2 site q) := fun t => t.2 ((paired sym q).mp t.1)

theorem freshImpossible (V : LinksQ) (b : Bool) (m : Memory) (w : Word Fr gTwo gTwo)
    {y : StQ gTwo} (run : Executes stepQO w (loadAt flat V b m) y) (clear : vacant y)
    (q : V3) : ¬ solo (y.1.1.2 site q) :=
  notSolo (beforeWrite b w run (atInput V b m) (fun k _ => clear k)) q

theorem noCell (V : LinksQ) (b : Bool) (m : Memory) (w : Word Fr gTwo gTwo)
    {y : StQ gTwo} (run : Executes stepQO w (loadAt flat V b m) y)
    (paid : charge w ⊆ keys) (fresh : y.1.1.1 (pairKey site) = false) (q : V3) :
    ¬ solo (y.1.1.2 site q) :=
  notSolo (underBill V b m w run paid fresh) q

theorem extraAddress (V : LinksQ) (b : Bool) (m : Memory) (w suffix : Word Fr gTwo gTwo)
    {y : StQ gTwo} (run : Executes stepQO w (loadAt flat V b m) y)
    (fresh : y.1.1.1 (pairKey site) = false) (q : V3) (cell : solo (y.1.1.2 site q))
    (same : charge suffix = keys) :
    4 ≤ calibration gTwo (charge (w.append suffix)) := by
  have out : ¬ charge w ⊆ keys := fun paid => noCell V b m w run paid fresh q cell
  rw [charge_append,same]
  have strict : keys ⊂ charge w ∪ keys :=
    ⟨Finset.subset_union_right,fun e => out (Finset.Subset.trans Finset.subset_union_left e)⟩
  have k := Finset.card_lt_card strict
  have e : calibration gTwo keys = 3 := ServingMotion.exact_bill site
  unfold calibration at e ⊢
  have eq : keys.card = 3 := by exact_mod_cast e
  rw [eq] at k
  change 4 ≤ ((charge w ∪ keys).card : NNReal)
  exact_mod_cast (show 4 ≤ (charge w ∪ keys).card from k)

theorem seedSolo (n : Amp) (nz : n ≠ (0,0)) (m : Memory) :
    solo ((launchOne n m).1.2 site inlet) := by
  change solo (joint n (dotJ 1 0))
  simp [solo,joint,dotJ,num,cmul,nilRow,Num4.ext_iff,Prod.ext_iff] at nz ⊢
  exact nz

theorem handoffSolo (a : Bool) (m : Memory) :
    solo ((actual a m).1.2 site site) ∧ solo ((actual a m).1.2 site LinkedScale.away) := by
  rw [(coordinates a m).1,(coordinates a m).2.1]
  cases a <;> unfold solo <;> decide

theorem noExact (V L : LinksQ) (b a : Bool) (m m' : Memory) (w : Word Fr gTwo gTwo)
    (n : Amp) (nz : n ≠ (0,0)) :
    ¬ Executes stepQO w (loadAt flat V b m) (put L (launchOne n m')) ∧
    ¬ Executes stepQO w (loadAt flat V b m) (put L (actual a m')) := by
  exact ⟨fun run => freshImpossible V b m w run (fun _ => rfl) inlet (seedSolo n nz m'),
    fun run => freshImpossible V b m w run (fun _ => rfl) site (handoffSolo a m').1⟩

end Seeker.SourceReach
