import C47Rays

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
namespace Seeker.Filter047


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045 Seeker.Lift046

open APFPaper6.TwoWays (Joint2)

def regular47 (z : Pair47) :=
  ∃ a w, a ≠ ((0,0) : Amp) ∧ z = times47 a w ∧ trim47 w ∈ rays47

theorem repeated47 (m : Memory) (b : Bool) (n : ℕ) :
    regular47 (vec47 (returned m b n)) := by
  cases b with
  | false =>
    refine ⟨lower39 (returned m false n),((0,0),(1,0)),live39 m false n,?_,by decide⟩
    have z := (upper45 m false n).mpr rfl
    simp [vec47,times47,z,mul42]
  | true =>
    cases n with
    | zero =>
      rw [first39]
      exact ⟨(0,4),((-1,1),(1,0)),by decide,rfl,by decide⟩
    | succ n =>
      have ne : upper39 (returned m true (n+1)) ≠ (0,0) :=
        fun h => (by decide : true ≠ false) ((upper45 m true (n+1)).mp h)
      refine ⟨_,((1,0),spin47 n),ne,Prod.ext ?_ (ratio47 m n),?_⟩
      · simp [vec47,times47,mul42]
      · apply List.mem_append_right
        exact List.mem_map.mpr ⟨_,list47 n,rfl⟩

def tested47 (f : Pair47) :=
  ∃ (p q : Amp) (g : Pair47), p ≠ (0,0) ∧ q ≠ (0,0) ∧
    times47 p f = times47 q g ∧ trim47 g ∈ rows47

theorem through47 (a : Amp) (f z : Pair47) :
    dot47 (times47 a f) z = mul42 a (dot47 f z) ∧
    dot47 f (times47 a z) = mul42 a (dot47 f z) := by
  constructor <;> apply Prod.ext <;> simp [times47,dot47,mul42] <;> ring

theorem clear47 {f z : Pair47} (a : tested47 f) (b : regular47 z) : dot47 f z ≠ (0,0) := by
  obtain ⟨p,q,g,_,nq,e,red⟩ := a
  obtain ⟨u,w,nu,rfl,h⟩ := b
  intro bad
  have y : dot47 (times47 p f) (times47 u w) = (0,0) := by
    rw [(through47 _ _ _).1,bad]
    simp [mul42]
  rw [e,(through47 _ _ _).1,(through47 u _ _).2] at y
  exact avoid47 red h (nonzero42 _ _ nu (nonzero42 _ _ nq y))

theorem direct47 (i k : ℕ) (m : Memory) (b : Bool) (n : ℕ)
    (f : tested47 (mat42 i k).1) : back42 i k (returned m b n) ≠ zeroJ := by
  intro h
  apply clear47 f (repeated47 m b n)
  exact (rows42 i k (returned m b n)).1.symm.trans (by rw [h]; rfl)

end Seeker.Filter047
