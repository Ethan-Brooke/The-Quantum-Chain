import Z44Rigid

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
namespace Seeker.Split044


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043

def constantOn44 (D : V3 → V3 → Bool) (F : JField) :=
  ∃ b : Bool, ∀ p q, F p q ≠ zeroJ → D p q = b

def realize44 {a : GCtx} (x : StQ (a,twoModulators)) (D : V3 → V3 → Bool) :=
  ∃ (v : Word Fr (a,twoModulators) (a,twoModulators)) (y : StQ (a,twoModulators)),
    charge v ⊆ keys ∧ Executes stepQO v x y ∧ blankBook44 y ∧
    y.1.1.2 = twist44 D x.1.1.2

theorem plain44 (D : V3 → V3 → Bool) (F : JField) (b : Bool)
    (h : ∀ p q, F p q ≠ zeroJ → D p q = b) :
    twist44 D F = if b then turnField F else F := by
  rw [global41]
  funext p q
  by_cases nz : F p q = zeroJ
  · cases b <;> cases e : D p q <;>
      simp [twist44,field,nz,e,joint,num,cmul,zeroJ]
  · cases b <;> simp [twist44,field,h p q nz]

theorem classify44 {a : GCtx} {x : StQ (a,twoModulators)} (b : Bool)
    (hx : orbit44 b x) (dx : blankBook44 x) (D : V3 → V3 → Bool) :
    realize44 x D ↔ constantOn44 D x.1.1.2 := by
  constructor
  · rintro ⟨v,y,_,go,dy,e⟩
    by_contra bad
    unfold constantOn44 at bad
    push Not at bad
    obtain ⟨p,q,n,h⟩ := bad true
    obtain ⟨r,z,m,k⟩ := bad false
    exact partial44 b hx (keep44 b v go hx) dx dy D p q r z
      (Bool.eq_false_iff.mpr h) (by cases E : D r z <;> first | rfl | exact (k E).elim) n m e
  · rintro ⟨c,h⟩
    have eq := plain44 D _ c h
    cases c with
    | false =>
      refine ⟨.nil _,x,?_,rfl,dx,eq.symm⟩
      exact Finset.empty_subset _
    | true =>
      let f : Fr (a,twoModulators) (a,twoModulators) := .knockBoth a
      refine ⟨.cons f (.nil _),actQO f x,?_,⟨_,⟨trivial,rfl⟩,rfl⟩,dx,eq.symm⟩
      change keptFrag gTwo _ _ f ∪ ∅ ⊆ keys
      rw [Finset.union_empty]
      unfold f
      rw [keptFrag,Finset.map_union]
      exact Finset.union_subset (Dispatch.wireCost APFMark.Inside.knockFirstWire)
        (Dispatch.wireCost knockSecondWire)

def branch44 : Ctx := ((0,1),twoModulators)
def step44 : Fr gTwo branch44 := .grid _ (.tick2 (0,0))
def split44 (b : Bool) (m : Memory) := actQO step44 (loadAt T T b m)
def plus44 : V3 := ⟨0,1,0⟩
def minus44 : V3 := ⟨0,-1,0⟩
def at44 (r : V3) : V3 → V3 → Bool := fun _ q => decide (q = r)

theorem splitLive44 (b : Bool) (m : Memory) :
    (split44 b m).1.1.2 site plus44 ≠ zeroJ ∧ (split44 b m).1.1.2 site minus44 ≠ zeroJ := by
  change tickSecondThrough 1 (T 1) (source b) site plus44 ≠ zeroJ ∧
    tickSecondThrough 1 (T 1) (source b) site minus44 ≠ zeroJ
  cases b <;> decide

theorem originalSplit44 (b : Bool) (m : Memory) :
    Executes stepQO (.cons step44 (.nil _)) (loadAt T T b m) (split44 b m) :=
  ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem noBranch44 (b : Bool) (m m' : Memory) {g : Ctx} (w : Word Fr gTwo g)
    {y : StQ g} (go : Executes stepQO w (loadAt T T b m') y) (clean : blankBook44 y) :
    y.1.1.2 ≠ twist44 (at44 plus44) (split44 b m).1.1.2 ∧
    y.1.1.2 ≠ twist44 (at44 minus44) (split44 b m).1.1.2 := by
  have h := before44 b m _ (originalSplit44 b m)
  have t := before44 b m' w go
  obtain ⟨p,n⟩ := splitLive44 b m
  exact ⟨partial44 b h t (fun _ => rfl) clean _ site minus44 site plus44 rfl rfl n p,
    partial44 b h t (fun _ => rfl) clean _ site plus44 site minus44 rfl rfl p n⟩

end Seeker.Split044
