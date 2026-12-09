import TwoSitesResult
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

abbrev Trio := Bool × Bool × Bool
def trim (z : Network) : Trio := (z.1.1,z.1.2,z.2.1)
def rotate (z : Trio) : Trio := (z.2.2,!z.1,z.2.1)
def compact (s : Room) := trim (ports s)

theorem reversible (u v : Trio) : rotate u = rotate v ↔ u = v := by
  revert u v
  decide

theorem threeBits (a : Bool) (m : Memory) :
    let s := released a m
    compact (advance s) = rotate (compact s) ∧
    compact (advance (advance s)) = rotate (compact (advance s)) ∧
    (∀ t : Room, (compact t).1 = true ↔ ready t) := by
  refine ⟨?_,?_,fun t => readsWriter t⟩
  · unfold compact
    rw [(flow m a).1,firstCode]
    cases a <;> rfl
  · unfold compact
    rw [(flow m a).2,(flow m a).1,firstCode]
    cases a <;> rfl

theorem twoBitsImpossible (m : Memory) (encode : Bool → PairBits)
    (f : PairBits → PairBits) (rev : Function.Injective f) (d : PairBits → Prop) :
    ¬ ∀ a, (d (encode a) ↔ ready (released a m)) ∧
      (d (f (encode a)) ↔ ready (advance (released a m))) ∧
      (d (f (f (encode a))) ↔ ready (advance (advance (released a m)))) := by
  intro h
  obtain ⟨u,v,w⟩ := h false
  obtain ⟨r,s,t⟩ := h true
  obtain ⟨a,b,c⟩ := guardTrace false m
  obtain ⟨i,j,k⟩ := guardTrace true m
  exact fiveRequired id f (fun x y => rev.eq_iff) d
    (fun _ _ e => iff_of_eq (congrArg d e)) (encode false) (encode true)
    (u.mpr a) (r.mpr i) (fun e => b (v.mp e)) (fun e => j (s.mp e))
    (w.mpr (c.mpr rfl)) (fun e => Bool.noConfusion (k.mp (t.mp e)))

theorem vacuumCollision (m : Memory) :
    let empty := sample (launch 0 0 0 0)
    compact (advance (released true m)) = trim empty ∧
    rotate (trim empty) ≠ trim empty ∧ exchange empty = empty := by
  unfold compact
  rw [(flow m true).1,firstCode]
  exact ⟨rfl,by decide,rfl⟩

end Seeker.FieldNetwork
