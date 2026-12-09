import C47Direct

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

def ordered47 (i k : ℕ) : Prop :=
  (i % 262144 = 161671 ∧ k % 131072 = 93834) ∨
  (i % 262144 = 141095 ∧ k % 131072 = 4598) ∨
  (i % 32768 = 27285 ∧ k % 262144 = 132119)

def permitted47 (i k : ℕ) : Prop :=
  6 ∣ i ∧ 6 ∣ k ∧ (ordered47 (i/6) (k/6) ∨ ordered47 (k/6) (i/6))

/-- External arithmetic conclusion. The interpolation proof is supplied separately. -/
def sieve47 : Prop :=
  ∀ i k, 6 ∣ i → 6 ∣ k → det42 (mat42 i k) = (0,0) →
    permitted47 i k ∧ tested47 (mat42 i k).1

theorem length47 {i k : ℕ} (h : permitted47 i k) :
    27588 ≤ i ∧ 27588 ≤ k ∧ 792714 ≤ max i k ∧ 874158 ≤ i+k := by
  obtain ⟨_,_,w⟩ := h
  unfold ordered47 at w
  omega

theorem needsMove47 (i k : ℕ) (l : Joint2) (h : tested47 (mat42 i k).1)
    (dead : back42 i k l = zeroJ) : ¬ regular47 (vec47 l) := by
  intro z
  apply clear47 h z
  exact (rows42 i k l).1.symm.trans (by rw [dead]; rfl)

theorem prior47 {A B j l : Joint2} (h : clean46 A B j l)
    (start : regular47 (vec47 B)) (off : ¬ regular47 (vec47 l)) :
    ∃ x y u v, clean46 A B x y ∧ axis42 u = 0 ∧ axis42 v = 0 ∧
      det42 (mat42 u v) ≠ (0,0) ∧ j = back42 u v x ∧ l = back42 u v y := by
  cases h with
  | start => exact False.elim (off start)
  | step u v pref a b c => exact ⟨_,_,u,v,pref,a,b,c,rfl,rfl⟩

theorem restrict47 (gate : sieve47) (C : NNReal) (hc : 1 ≤ C)
    (hr : Respects C) (hq : RespectsQ C) (m : Memory) (n : ℕ) (a b : Bool)
    (h : whole46 C m n a b) :
    ∃ j l i k, clean46 (returned m a n) (returned m b n) j l ∧
      permitted47 i k ∧ 792714 ≤ max i k ∧ 874158 ≤ i+k ∧
      back42 i k j ≠ zeroJ ∧ back42 i k l = zeroJ ∧ ¬ regular47 (vec47 l) ∧
      (∀ (w : Memory) (c : Bool) (d : ℕ), back42 i k (returned w c d) ≠ zeroJ) ∧
      ∃ x y u v, clean46 (returned m a n) (returned m b n) x y ∧
        axis42 u = 0 ∧ axis42 v = 0 ∧ det42 (mat42 u v) ≠ (0,0) ∧
        j = back42 u v x ∧ l = back42 u v y := by
  obtain ⟨j,l,i,k,ch,hi,hk,z,_,yes,no⟩ := (first46 C hc hr hq m n a b).mp h
  have nz : mat42 i k ≠ (( (0,0),(0,0) ),( (0,0),(0,0) )) := by
    intro e
    have r := rows42 i k j
    rw [e] at r
    simp [mul42,upper39,lower39,Prod.mk.injEq] at r
    apply yes
    have s : seed42 (back42 i k j) = back42 i k j := rfl
    rw [← s]
    simp [seed42,gainPair,zeroJ,r.1.1,r.1.2,r.2.1,r.2.2]
  have times := periods43 i k hi hk nz
  obtain ⟨p,f⟩ := gate i k times.1 times.2 z
  have moved := needsMove47 i k l f no
  exact ⟨j,l,i,k,ch,p,(length47 p).2.2.1,(length47 p).2.2.2,yes,no,moved,
    fun w c d => direct47 i k w c d f,prior47 ch (repeated47 m b n) moved⟩

end Seeker.Filter047
