import Y43Parity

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
namespace Seeker.Spectrum043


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042

open APFPaper6.TwoWays (Joint2)
def diag43 (n : ℕ) : Amp :=
  mul42 ((up42 n site).r,(up42 n site).x) ((down42 n site).y,(down42 n site).z)
def cross43 (n : ℕ) : Amp :=
  mul42 ((down42 n site).r,(down42 n site).x) ((up42 n site).y,(up42 n site).z)

theorem factor43 (i k : ℕ) : det42 (mat42 i k) =
    mul42 (diag43 i) (diag43 k) - mul42 (cross43 i) (cross43 k) := by
  apply Prod.ext <;> simp [diag43,cross43,mat42,det42,mul42] <;> ring

def strong43 (i : ℕ) : Prop := ∃ t a b c d : ℤ, t ≠ 0 ∧
  diag43 i = (t*(1+2*a),t*(2*b)) ∧ cross43 i = (t*(4*c),t*(4*d))

def weak43 (i : ℕ) : Prop := ∃ t a b c d : ℤ, t ≠ 0 ∧
  diag43 i = (t*a,t*b) ∧ cross43 i = (t*c,t*d) ∧ ¬ (4 ∣ a ∧ 4 ∣ b)

theorem relax43 {i : ℕ} (h : strong43 i) : weak43 i := by
  obtain ⟨t,a,b,c,d,n,x,y⟩ := h
  exact ⟨t,1+2*a,2*b,4*c,4*d,n,x,y,by omega⟩

theorem matrix43 (i : ℕ) (s a b c d e f g h : ℤ) (ne : s ≠ 0)
    (l : up42 i site = ⟨s*(1+2*a),s*(2*b),s*(2*c),s*(2*d)⟩)
    (r : down42 i site = ⟨s*(2*e),s*(2*f),s*(1+2*g),s*(2*h)⟩) : strong43 i := by
  refine ⟨s*s,a+g+2*a*g-2*b*h,h+b+2*a*h+2*b*g,e*c-f*d,e*d+f*c,mul_ne_zero ne ne,?_,?_⟩
  all_goals simp [diag43,cross43,mul42,l,r]
  all_goals try constructor <;> ring

theorem mixed43 {i k : ℕ} (l : strong43 i) (r : weak43 k) :
    det42 (mat42 i k) ≠ (0,0) := by
  obtain ⟨s,a,b,c,d,ns,x,y⟩ := l
  obtain ⟨t,e,f,g,h,nt,u,v,odd⟩ := r
  intro z
  rw [factor43,x,y,u,v] at z
  let P := (1+2*a)*e-2*b*f-4*c*g+4*d*h
  let Q := (1+2*a)*f+2*b*e-4*c*h-4*d*g
  have p : P = 0 := (mul_eq_zero.mp (show s*t*P = 0 from calc
    _ = (mul42 (s*(1+2*a),s*(2*b)) (t*e,t*f) -
        mul42 (s*(4*c),s*(4*d)) (t*g,t*h)).1 := by simp [P,mul42]; ring
    _ = 0 := congrArg Prod.fst z)).resolve_left (mul_ne_zero ns nt)
  have q : Q = 0 := (mul_eq_zero.mp (show s*t*Q = 0 from calc
    _ = (mul42 (s*(1+2*a),s*(2*b)) (t*e,t*f) -
        mul42 (s*(4*c),s*(4*d)) (t*g,t*h)).2 := by simp [Q,mul42]; ring
    _ = 0 := congrArg Prod.snd z)).resolve_left (mul_ne_zero ns nt)
  unfold P at p
  unfold Q at q
  apply odd
  constructor
  · refine ⟨(a^2-b^2)*e-2*a*b*f+(1-2*a)*(c*g-d*h)+2*b*(c*h+d*g),?_⟩
    linear_combination (1-2*a)*p + 2*b*q
  · refine ⟨(a^2-b^2)*f+2*a*b*e+(1-2*a)*(c*h+d*g)-2*b*(c*g-d*h),?_⟩
    linear_combination (1-2*a)*q - 2*b*p

theorem obstruction43 {A B : Joint2} (h : break42 A B) :
    ∃ j l i k, chain42 A B j l ∧ 6 ∣ i ∧ 6 ∣ k ∧
      back42 i k j ≠ zeroJ ∧ back42 i k l = zeroJ ∧
      det42 (mat42 i k) = (0,0) ∧ ¬ (strong43 i ∧ weak43 k) ∧
      ¬ (weak43 i ∧ strong43 k) := by
  obtain ⟨j,l,i,k,ch,a,b,on,off,z,nz,_⟩ := dim42 h
  obtain ⟨f,g⟩ := periods43 i k a b nz
  have symm : det42 (mat42 k i) = (0,0) := by
    rw [← z,factor43,factor43]
    apply Prod.ext <;> simp [mul42] <;> ring
  exact ⟨j,l,i,k,ch,f,g,on,off,z,fun w => mixed43 w.1 w.2 z,fun w => mixed43 w.2 w.1 symm⟩

end Seeker.Spectrum043
