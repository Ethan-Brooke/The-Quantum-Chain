import TwoSitesBasis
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
namespace Seeker.FieldNetwork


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
set_option maxHeartbeats 6000000

def opposed (a b c d : ℤ) : TwoWays.Joint2 :=
  (⟨0,0,a,b⟩,⟨c,d,0,0⟩)
def launch (a b c d : ℤ) := onlyAtJ site site (opposed a b c d)
def east (a b c d : ℤ) : TwoWays.Joint2 :=
  (⟨b,-a,0,0⟩,⟨-c,-d,0,0⟩)
def back (a b c d : ℤ) : TwoWays.Joint2 :=
  (⟨-2*a+2*b,-2*a-2*b,0,0⟩,⟨-2*c+2*d,-2*c-2*d,4*c,4*d⟩)

theorem eachRow (j : TwoWays.Joint2) (q : V3) :
    passage relayLink (onlyAtJ site site j) site q =
      (pass (MarkGrid.onlyAt site j.1) q,pass (MarkGrid.onlyAt site j.2) q) ∧
    twiceQ relayLink (onlyAtJ site site j) site q =
      (pass (pass (MarkGrid.onlyAt site j.1)) q,pass (pass (MarkGrid.onlyAt site j.2)) q) := by
  have l : (fun v => (onlyAtJ site site j site v).1) = MarkGrid.onlyAt site j.1 := by
    funext v
    by_cases e : v = site <;> simp [onlyAtJ,MarkGrid.onlyAt,e,zeroJ]
  have r : (fun v => (onlyAtJ site site j site v).2) = MarkGrid.onlyAt site j.2 := by
    funext v
    by_cases e : v = site <;> simp [onlyAtJ,MarkGrid.onlyAt,e,zeroJ]
  rw [← l,← r]
  exact ⟨rfl,rfl⟩

theorem transportTable (a b c d : ℤ) :
    let F := launch a b c d
    passage relayLink F site site = zeroJ ∧
    passage relayLink F site corner = east a b c d ∧
    twiceQ relayLink F site site = back a b c d ∧
    twiceQ relayLink F site corner = zeroJ := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := sampleBasis
  dsimp only [launch]
  rw [(eachRow _ site).1,(eachRow _ corner).1,(eachRow _ site).2,(eachRow _ corner).2]
  simp only [expandAt,passMix]
  unfold mix
  rw [h1,h2,h3,h4,h5,h6,h7,h8]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [opOn,cmul,nadd,opposed,east,back,zeroJ] <;> ring

end Seeker.FieldNetwork
