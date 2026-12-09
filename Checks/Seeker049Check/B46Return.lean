import B46Table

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
namespace Seeker.Lift046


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045

def home46 (i : ℕ) : M46 :=
  let a := up42 i site
  let b := down42 i site
  (((a.r,a.x),(b.r,b.x)),((a.y,a.z),(b.y,b.z)))

def scale46 (s : ℤ) (x : Amp) : Amp := (s*x.1,s*x.2)
def times46 (s : ℤ) (x : M46) : M46 :=
  ((scale46 s x.1.1,scale46 s x.1.2),(scale46 s x.2.1,scale46 s x.2.2))

def covered46 (i : ℕ) : Prop :=
  ∃ (j : Fin 8) (s p : ℤ) (x : M46), s ≠ 0 ∧ p ≠ 0 ∧ times46 p (home46 i) = times46 s x ∧ reduce46 x = class46 j

theorem mulScale46 (s t : ℤ) (x y : Amp) :
    mul42 (scale46 s x) (scale46 t y) = scale46 (s*t) (mul42 x y) := by
  apply Prod.ext <;> simp [mul42,scale46] <;> ring

theorem exclude46 {i k : ℕ} (a : covered46 i) (b : covered46 k) :
    det42 (mat42 i k) ≠ (0,0) := by
  obtain ⟨j,s,p,x,ns,_,l,hx⟩ := a
  obtain ⟨u,t,q,y,nt,_,r,hy⟩ := b
  intro eq
  rw [factor43] at eq
  have z : mul42 (d46 (home46 i)) (d46 (home46 k)) =
      mul42 (e46 (home46 i)) (e46 (home46 k)) := sub_eq_zero.mp eq
  have scaled : mul42 (d46 (times46 p (home46 i))) (d46 (times46 q (home46 k))) =
      mul42 (e46 (times46 p (home46 i))) (e46 (times46 q (home46 k))) := by
    simp only [d46,e46,times46,mulScale46]
    exact congrArg (scale46 (p*p*(q*q))) z
  rw [l,r] at scaled
  simp only [d46,e46,times46,mulScale46] at scaled
  have nz := mul_ne_zero (mul_ne_zero ns ns) (mul_ne_zero nt nt)
  apply conflict46 x y j u hx hy
  exact Prod.ext (mul_left_cancel₀ nz (congrArg Prod.fst scaled))
    (mul_left_cancel₀ nz (congrArg Prod.snd scaled))

theorem remaining46 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C)
    (m : Memory) (n : ℕ) (a b : Bool)
    (w : adaptive45 C (finish45 m a n) (finish45 m b n)) :
    ∃ j l i k, chain42 (returned m a n) (returned m b n) j l ∧ 6 ∣ i ∧ 6 ∣ k ∧
      back42 i k j ≠ zeroJ ∧ back42 i k l = zeroJ ∧
      det42 (mat42 i k) = (0,0) ∧ ¬ (covered46 i ∧ covered46 k) ∧
      ¬ (strong43 i ∧ weak43 k) ∧ ¬ (weak43 i ∧ strong43 k) := by
  have br := (decision45 C hc hr hq m n a b).1.mp w
  obtain ⟨j,l,i,k,ch,hi,hk,on,off,z,left,right⟩ := obstruction43 br
  exact ⟨j,l,i,k,ch,hi,hk,on,off,z,fun both => exclude46 both.1 both.2 z,left,right⟩

end Seeker.Lift046
