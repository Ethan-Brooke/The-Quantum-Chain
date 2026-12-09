import TrackStep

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

def dy (u : Bool) : ℤ := if u then 1 else -1

/-- The four closed paths that return to the negative x output.
    The signs choose the initial y and z directions. -/
def flux (L : LinksQ) (u v : Bool) : ZMod 4 :=
  (if u then L 1 site else -L 1 ⟨0,-1,0⟩) +
  (if v then L 2 ⟨0,dy u,0⟩ else -L 2 ⟨0,dy u,-1⟩) +
  L 0 ⟨0,dy u,dy v⟩ +
  (if u then -L 1 ⟨1,0,dy v⟩ else L 1 ⟨1,-1,dy v⟩) +
  (if v then -L 2 ⟨1,0,0⟩ else L 2 ⟨1,0,-1⟩) +
  (-L 0 site)

def armSum (L : LinksQ) (u : Bool) : ℂ := ph (flux L u true) + ph (flux L u false)

theorem frontSeed (d : Num4) (q : V3) :
    front (MarkGrid.onlyAt site d q) = if q = site then front d else 0 := by
  by_cases e : q = site <;> simp [MarkGrid.onlyAt,e,front]

theorem backSeed (d : Num4) (q : V3) :
    backC (MarkGrid.onlyAt site d q) = if q = site then backC d else 0 := by
  by_cases e : q = site <;> simp [MarkGrid.onlyAt,e,backC]

theorem paths (L : LinksQ) (d : Num4) :
    backC (atHome L d) =
      (armSum L false - armSum L true) * front d -
      Complex.I * (armSum L true + armSum L false) * backC d := by
  change backC (roundTrip L (MarkGrid.onlyAt site d) site) = _
  simp only [roundTrip,goB,goF,frontSeed,backSeed]
  simp (config := { decide := true }) only [ite_true,ite_false,zero_add,add_zero,
    sub_zero,zero_sub,mul_zero]
  norm_num [armSum,flux,dy,phaseAdd,MarkGrid.ahead,MarkGrid.behind,site]
  ring_nf
  have i3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ,Complex.I_sq,neg_one_mul]
  simp only [Complex.I_sq,i3]
  ring

theorem fluxGauge (L : LinksQ) (u v : Bool) (g : V3 → ZMod 4) :
    flux (Quarter.turnLinksAll g L) u v = flux L u v := by
  cases u <;> cases v <;>
    norm_num [flux,dy,Quarter.turnLinksAll,APFSib.Links.turnLinks,MarkGrid.ahead,site] <;> abel

end Seeker.ReturnForm
