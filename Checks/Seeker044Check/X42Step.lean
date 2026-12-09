import X42Orbit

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
theorem advance42 {A B : Joint2} (nb : ¬ break42 A B)
    {c d : GCtx} (t : TiedGrid.Fr c d) (x y : Quarter.SQ)
    (a : aligned42 A B c x y)
    (pay : keptFrag gTwo _ _ (.grid twoModulators t) ⊆ keys)
    (ok : Quarter.runsQ t x) :
    Quarter.runsQ t y ∧ aligned42 A B d (Quarter.actQ t x) (Quarter.actQ t y) := by
  obtain ⟨book,tx,ty,j,l,i,k,ch,ax,ay,u,v⟩ := a
  cases t with
  | rd | rdPair =>
    refine ⟨?_,book,tx,ty,j,l,i,k,ch,ax,ay,u,v⟩
    simp only [Quarter.runsQ,TiedGrid.runs,← book]
    exact ok
  | tick1 =>
    refine ⟨trivial,book,tx,ty,j,l,i+1,k,ch,congrArg (·+1) ax,ay,?_,?_⟩
    · change tickFirstThrough (c.1+1) (x.2.1 (c.1+1)) x.1.2 = _
      rw [u,tx,ax]; exact one42 i k j
    · change tickFirstThrough (c.1+1) (y.2.1 (c.1+1)) y.1.2 = _
      rw [v,ty,ax]; exact one42 i k l
  | tick2 =>
    refine ⟨trivial,book,tx,ty,j,l,i,k+1,ch,ax,congrArg (·+1) ay,?_,?_⟩
    · change tickSecondThrough (c.2+1) (x.2.2 (c.2+1)) x.1.2 = _
      rw [u,tx,ay]; exact two42 i k j
    · change tickSecondThrough (c.2+1) (y.2.2 (c.2+1)) y.1.2 = _
      rw [v,ty,ay]; exact two42 i k l
  | mk way w s =>
    have token := MarkPhase.oneKey _ (pay (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩))
    exact False.elim (Sum.inl_ne_inr token)
  | mkPair w s =>
    have token := MarkPhase.oneKey _ (pay (Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩))
    simp only [pairKey,TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at token
    obtain ⟨rfl,h1,h2,rfl⟩ := token
    have eq : c = (0,0) := Prod.ext h1 h2
    subst c
    have live : back42 i k j ≠ zeroJ := by
      change seed42 (x.1.2 site site) ≠ zeroJ at ok
      rw [u] at ok
      exact ok
    have other : back42 i k l ≠ zeroJ := fun dead =>
      nb ⟨j,l,i,k,ch,ax.symm,ay.symm,live,dead⟩
    refine ⟨?_,restart42 A B (.step i k ch ax.symm ay.symm live other) _ _ ?_ tx ty ?_ ?_⟩
    · change seed42 (y.1.2 site site) ≠ zeroJ
      rw [v]; exact other
    · exact congrArg (fun b => Function.update b (pairKey site) true) book
    · exact congrArg (fun F : JField => onlyAtJ site site (seed42 (F site site))) u
    · exact congrArg (fun F : JField => onlyAtJ site site (seed42 (F site site))) v

end Seeker.Kernel042
