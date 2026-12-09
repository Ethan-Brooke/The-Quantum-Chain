import C47Gate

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

def fine47 (a : Amp) : Amp := (a.1 % 8192,a.2 % 8192)
def highRows47 : List Pair47 :=
  [((1,0),(1694,3586)),((1,0),(6546,3630)),((1,0),(7308,2942)),
   ((1694,3586),(1,0)),((6546,3630),(1,0)),((7308,2942),(1,0))]

def refined47 (f : Pair47) :=
  ∃ (p q : Amp) (g : Pair47), p ≠ (0,0) ∧ q ≠ (0,0) ∧
    times47 p f = times47 q g ∧ (fine47 g.1,fine47 g.2) ∈ highRows47

theorem reduce47 {f : Pair47} (h : refined47 f) : tested47 f := by
  obtain ⟨p,q,g,hp,hq,e,t⟩ := h
  have dec : ∀ z ∈ highRows47, trim47 z ∈ rows47 := by decide +kernel
  have key : ∀ z : Amp, rem47 (fine47 z) = rem47 z := by
    intro z
    apply Prod.ext <;> simp only [fine47,rem47] <;> omega
  have ok := dec _ t
  simp only [trim47,key] at ok
  exact ⟨p,q,g,hp,hq,e,ok⟩

/-- Two independently inspectable parts of the arithmetic argument. -/
def long47 : Prop :=
  ∀ i k, 6 ∣ i → 6 ∣ k → det42 (mat42 i k) = (0,0) →
    permitted47 i k ∧ refined47 (mat42 i k).1

def shortPrior47 : Prop :=
  ∀ (u v : ℕ), 6 ∣ u → 6 ∣ v → u ≤ 1866 → v ≤ 1866 →
    ∀ (m : Memory) (b : Bool) (n : ℕ) (f : Pair47), refined47 f →
      dot47 f (vec47 (back42 u v (returned m b n))) ≠ (0,0)

theorem coarse47 (h : long47) : sieve47 := by
  intro i k a b z
  have r := h i k a b z
  exact ⟨r.1,reduce47 r.2⟩

theorem stepCount47 (u v : ℕ) (a : axis42 u = 0) (b : axis42 v = 0)
    (h : det42 (mat42 u v) ≠ (0,0)) : 6 ∣ u ∧ 6 ∣ v := by
  apply periods43 u v a b
  intro e
  exact h (by rw [e]; rfl)

theorem earlier47 (gate : long47) (small : shortPrior47)
    (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (n : ℕ) (a b : Bool) (h : whole46 C m n a b) :
    ∃ x y u v i k, clean46 (returned m a n) (returned m b n) x y ∧
      axis42 u = 0 ∧ axis42 v = 0 ∧ det42 (mat42 u v) ≠ (0,0) ∧
      permitted47 i k ∧ det42 (mat42 i k) = (0,0) ∧
      back42 i k (back42 u v x) ≠ zeroJ ∧ back42 i k (back42 u v y) = zeroJ ∧
      (1872 ≤ max u v ∨ ∀ (w : Memory) (c : Bool) (d : ℕ), y ≠ returned w c d) := by
  obtain ⟨j,l,i,k,ch,hi,hk,z,_,yes,no⟩ := (first46 C hc hr hq m n a b).mp h
  have nz : mat42 i k ≠ (((0,0),(0,0)),((0,0),(0,0))) := by
    intro e
    have r := rows42 i k j
    rw [e] at r
    simp [mul42,upper39,lower39,Prod.mk.injEq] at r
    apply yes
    have s : seed42 (back42 i k j) = back42 i k j := rfl
    rw [← s]
    simp [seed42,gainPair,zeroJ,r.1.1,r.1.2,r.2.1,r.2.2]
  have t := periods43 i k hi hk nz
  obtain ⟨p,f⟩ := gate i k t.1 t.2 z
  have moved := needsMove47 i k l (reduce47 f) no
  obtain ⟨x,y,u,v,pre,hu,hv,nd,rfl,rfl⟩ := prior47 ch (repeated47 m b n) moved
  refine ⟨x,y,u,v,i,k,pre,hu,hv,nd,p,z,yes,no,?_⟩
  have count := stepCount47 u v hu hv nd
  by_cases big : 1872 ≤ max u v
  · exact Or.inl big
  right
  intro w c d e
  have clear := small u v count.1 count.2 (by omega) (by omega) w c d _ f
  rw [← e] at clear
  exact clear ((rows42 i k (back42 u v y)).1.symm.trans (by rw [no]; rfl))

end Seeker.Filter047
