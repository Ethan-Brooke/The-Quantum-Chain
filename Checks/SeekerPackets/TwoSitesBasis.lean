import R467Result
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

def corner : V3 := ⟨1,1,1⟩
def pass (f : Field) : Field :=
  tickThrough 0 (relayLink 0) (tickThrough 2 (relayLink 2) (tickThrough 1 (relayLink 1) f))

theorem turnMix (n : ℕ) (x y d : Num4) :
    iTurn^[n] (opOn x y d) = opOn (iTurn^[n] x) (iTurn^[n] y) d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',ih]
    apply Num4.ext <;> simp [iTurn_apply,opOn,cmul,nadd] <;> ring

theorem powerMix (n : ZMod 4) (x y d : Num4) :
    iPow n (opOn x y d) = opOn (iPow n x) (iPow n y) d :=
  turnMix n.val x y d

theorem relayMix (x y d : Num4) :
    relay (opOn x y d) = opOn (relay x) (relay y) d := by
  apply Num4.ext <;> simp [relay,opOn,cmul,nadd] <;> ring

theorem mixThrough (k : Fin 3) (d : Num4) (f g : Field) :
    tickThrough k (relayLink k) (mix d f g) =
      mix d (tickThrough k (relayLink k) f) (tickThrough k (relayLink k) g) := by
  funext p
  simp only [tickThrough,mix,relayMix,powerMix]
  apply Num4.ext <;> simp [trueFrom,opOn,cmul,nadd]

theorem passMix (d : Num4) (f g : Field) :
    pass (mix d f g) = mix d (pass f) (pass g) := by
  unfold pass
  simp only [mixThrough]

theorem sampleBasis :
    pass north site = ⟨0,0,0,0⟩ ∧ pass south site = ⟨0,0,0,0⟩ ∧
    pass north corner = ⟨-1,0,0,0⟩ ∧ pass south corner = ⟨0,-1,0,0⟩ ∧
    pass (pass north) site = ⟨-2,-2,4,0⟩ ∧ pass (pass south) site = ⟨-2,-2,0,0⟩ ∧
    pass (pass north) corner = ⟨0,0,0,0⟩ ∧ pass (pass south) corner = ⟨0,0,0,0⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Seeker.FieldNetwork
