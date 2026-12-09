import V41Done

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

def echo42 (j : Joint2) (f g r s : Field) : JField := fun p q =>
  let u := num (upper39 j) (f p)
  let v := num (lower39 j) (g p)
  (opOn (r q) (s q) ⟨v.r,v.x,u.r,u.x⟩,
   opOn (r q) (s q) ⟨v.y,v.z,u.y,u.z⟩)

def seed42 (j : Joint2) := gainPair false j

theorem initial42 (j : Joint2) :
    echo42 j Seeker.Return.north Seeker.Return.south Seeker.Return.north Seeker.Return.south =
    onlyAtJ site site (seed42 j) := by
  funext p q
  by_cases a : p = site <;> by_cases b : q = site <;>
    apply Prod.ext <;> apply Num4.ext <;>
    simp [echo42,Seeker.Return.north,Seeker.Return.south,MarkGrid.onlyAt,onlyAtJ,a,b,seed42,
      upper39,lower39,gainPair,num,opOn,cmul,nadd,zeroJ]

theorem trans42 (j : Joint2) (f g r s : Field) :
    MarkPhase.transpose (echo42 j f g r s) = echo42 (swapJ j) r s f g := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [MarkPhase.transpose,echo42,swapJ,upper39,lower39,num,opOn,cmul,nadd] <;> ring

theorem right42 (j : Joint2) (f g r s : Field) (k : Fin 3) :
    tickSecondThrough k (T k) (echo42 j f g r s) = echo42 j f g (hop T k r) (hop T k s) := by
  funext p q
  let u := num (upper39 j) (f p)
  let v := num (lower39 j) (g p)
  exact Prod.ext (congrFun (mixHop T k ⟨v.r,v.x,u.r,u.x⟩ r s) q)
    (congrFun (mixHop T k ⟨v.y,v.z,u.y,u.z⟩ r s) q)

theorem left42 (j : Joint2) (f g r s : Field) (k : Fin 3) :
    tickFirstThrough k (T k) (echo42 j f g r s) = echo42 j (hop T k f) (hop T k g) r s := by
  change MarkPhase.transpose (tickSecondThrough k (T k) (MarkPhase.transpose (echo42 j f g r s))) = _
  rw [trans42,right42,trans42]
  rfl

end Seeker.Kernel042
