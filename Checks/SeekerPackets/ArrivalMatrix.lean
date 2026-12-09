import ArrivalWord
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
namespace Seeker.Arrival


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
set_option maxHeartbeats 20000000

def across (f : Field) := pass (pass (pass (pass f)))
theorem basisReturn :
    across north site = ⟨0,-8,-6,6⟩ ∧ across south site = ⟨0,4,-18,-6⟩ := by
  exact ⟨rfl,rfl⟩

theorem longRows (j : TwoWays.Joint2) :
    let F := onlyAtJ site site j
    twiceQ relayLink (twiceQ relayLink F) site site =
    (across (MarkGrid.onlyAt site j.1) site,across (MarkGrid.onlyAt site j.2) site) := by
  have l : (fun v => (onlyAtJ site site j site v).1) = MarkGrid.onlyAt site j.1 := by
    funext v
    by_cases e : v = site <;> simp [onlyAtJ,MarkGrid.onlyAt,e,zeroJ]
  have r : (fun v => (onlyAtJ site site j site v).2) = MarkGrid.onlyAt site j.2 := by
    funext v
    by_cases e : v = site <;> simp [onlyAtJ,MarkGrid.onlyAt,e,zeroJ]
  rw [← l,← r]
  rfl

theorem linearReturn (j : Num4) :
    across (MarkGrid.onlyAt site j) site = opOn ⟨0,-8,-6,6⟩ ⟨0,4,-18,-6⟩ j := by
  rw [expandAt]
  unfold across
  simp only [passMix]
  change opOn (across north site) (across south site) j = _
  rw [basisReturn.1,basisReturn.2]


theorem longGain (a b c d : ℤ) :
    gainPair false (twiceQ relayLink (twiceQ relayLink (FieldNetwork.launch a b c d)) site site) =
      FieldNetwork.opposed (-18*a+6*b) (-6*a-18*b) (8*d) (-8*c) := by
  unfold FieldNetwork.launch
  rw [longRows,linearReturn,linearReturn]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [gainPair,FieldNetwork.opposed,opOn,cmul,nadd] <;> ring

theorem longGuard (a b c d : ℤ) :
    gainPair false (twiceQ relayLink (twiceQ relayLink (FieldNetwork.launch a b c d)) site site) ≠ zeroJ ↔
      FieldNetwork.opposed a b c d ≠ zeroJ := by
  rw [longGain]
  simp [FieldNetwork.opposed,zeroJ,Prod.ext_iff]
  omega

theorem shortGuard (a b c d : ℤ) :
    gainPair false (twiceQ relayLink (FieldNetwork.launch a b c d) site site) ≠ zeroJ ↔
      c ≠ 0 ∨ d ≠ 0 := by
  rw [(transportTable a b c d).2.2.1]
  simp [FieldNetwork.back,zeroJ,gainPair,Prod.ext_iff]
  omega

end Seeker.Arrival
