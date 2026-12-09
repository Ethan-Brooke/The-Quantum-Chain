import TwoSitesLocal
import TwoSitesMinimum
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

theorem startLayer (j : TwoWays.Joint2) : layer 0 (onlyAtJ site site j) := by
  intro p q n
  have ne : q ≠ site := by
    rintro rfl
    exact n (by simp [band,site])
  simp [onlyAtJ,ne]

noncomputable def cycle3 (L : LinksQ) (F : JField) :=
  localStep L (localStep L (localStep L F))

theorem autonomous (L : LinksQ) {F : JField} (h : layer 0 F) :
    cycle3 L F = passage L F ∧ layer 0 (passage L F) := by
  have h1 := carryLayer L 1 (F := F) h
  have h2 := carryLayer L 2 (F := tick L 1 F) h1
  refine ⟨?_,carryLayer L 0 (F := tick L 2 (tick L 1 F)) h2⟩
  unfold cycle3
  rw [noClock L 1 (F := F) h,noClock L 2 (F := tick L 1 F) h1,
      noClock L 0 (F := tick L 2 (tick L 1 F)) h2]
  rfl

theorem sixLocal (L : LinksQ) (j : TwoWays.Joint2) :
    let F := onlyAtJ site site j
    cycle3 L F = passage L F ∧ cycle3 L (cycle3 L F) = twiceQ L F := by
  obtain ⟨e,h⟩ := autonomous L (startLayer j)
  refine ⟨e,?_⟩
  rw [e,(autonomous L h).1]
  rfl

theorem projection (s : Room) (h : ∃ a b c d, s.1.2 = launch a b c d) :
    let F := s.1.2
    sample (cycle3 relayLink F) = exchange (sample F) ∧
    sample (cycle3 relayLink (cycle3 relayLink F)) = exchange (sample (cycle3 relayLink F)) ∧
    ((exchange (exchange (sample F))).1.1 = true ↔ ready (advance (advance s))) := by
  intro F
  have local6 : cycle3 relayLink F = passage relayLink F ∧
      cycle3 relayLink (cycle3 relayLink F) = twiceQ relayLink F := by
    obtain ⟨a,b,c,d,e⟩ := h
    unfold F
    rw [e]
    exact sixLocal relayLink (opposed a b c d)
  obtain ⟨first,second⟩ := admittedFamily h
  rw [local6.2,local6.1]
  refine ⟨first,second,?_⟩
  unfold F
  rw [← first,← second]
  exact readsWriter (advance (advance s))

end Seeker.FieldNetwork
