import MarkPhaseBoundary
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
namespace Seeker.Coupling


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

/-- Complex conjugation with a change of sign on opposite headings. -/
def adj (r : ℤ) (u : Num4) : Num4 := ⟨r*u.r,-r*u.x,-r*u.y,r*u.z⟩
def conjJ (r : ℤ) (j : TwoWays.Joint2) : TwoWays.Joint2 := (adj r j.1,adj (-r) j.2)
def parity (j : ℤ) := if j % 4 < 2 then (-1:ℤ) else 1
def height (p : V3) := p.x + p.y + p.z
def signAt (n : ℤ) (p q : V3) := parity (height p + height q - n)
def reflectQ (n : ℤ) (F : JField) : JField :=
  fun p q => conjJ (signAt n p q) (F p q)

theorem shiftTwo (j : ℤ) : parity (j+2) = -parity j := by
  unfold parity
  split <;> split <;> omega

theorem neighbors (p : V3) (k : Fin 3) :
    height (MarkGrid.behind k p) = height p - 1 ∧ height (MarkGrid.ahead k p) = height p + 1 := by
  fin_cases k <;> simp [height,MarkGrid.behind,MarkGrid.ahead] <;> omega

theorem stride (n : ℤ) (p q : V3) (k : Fin 3) :
    signAt n p (MarkGrid.behind k q) = signAt (n+1) p q ∧
    signAt n p (MarkGrid.ahead k q) = -signAt (n+1) p q ∧
    signAt (n+2) p q = -signAt n p q := by
  unfold signAt
  rw [(neighbors q k).1,(neighbors q k).2]
  refine ⟨congrArg parity (by ring),?_,?_⟩
  · rw [show height p + (height q + 1) - n = height p + height q - (n+1) + 2 by ring,shiftTwo]
  · have e := shiftTwo (height p + height q - (n+2))
    rw [show height p + height q - (n+2) + 2 = height p + height q - n by ring] at e
    omega

def RealLinks (L : LinksQ) := ∀ k p, L k p = 0 ∨ L k p = 2

theorem twoTurn (v : Num4) :
    APFSib.Links.iPow 2 v = APFOne.Signed.negN v := by
  change APFSib.Links.iTurn (APFSib.Links.iTurn v) = _
  simp [APFSib.Links.iTurn,turnInPlace,qmul,Signed.negN]

theorem through (k : Fin 3) (L : LinksQ) (h : RealLinks L) (f g : Field)
    (q : V3) (r : ℤ)
    (a : g (MarkGrid.behind k q) = adj r (f (MarkGrid.behind k q)))
    (b : g (MarkGrid.ahead k q) = adj (-r) (f (MarkGrid.ahead k q))) :
    tickThrough k (L k) g q = adj r (tickThrough k (L k) f q) := by
  have z (v : Num4) : APFSib.Links.iPow 0 v = v := rfl
  have t : -(2:ZMod 4) = 2 := rfl
  unfold tickThrough
  rw [a,b]
  rcases h k (MarkGrid.behind k q) with l|l <;> rcases h k q with m|m <;>
    rw [l,m] <;> apply Num4.ext <;>
    simp [t,twoTurn,z,APFSib.Links.trueFrom,MarkWorld.relay,adj,Signed.negN] <;> ring

theorem secondTurn (k : Fin 3) (L : LinksQ) (h : RealLinks L) (n : ℤ) (F : JField) :
    tickSecondThrough k (L k) (reflectQ n F) =
      reflectQ (n+1) (tickSecondThrough k (L k) F) := by
  funext p q
  obtain ⟨l,r,_⟩ := stride n p q k
  apply Prod.ext
  · exact through k L h (fun u => (F p u).1) (fun u => (reflectQ n F p u).1) q (signAt (n+1) p q)
      (by simp only [reflectQ,conjJ,l]) (by simp only [reflectQ,conjJ,r])
  · exact through k L h (fun u => (F p u).2) (fun u => (reflectQ n F p u).2) q (-(signAt (n+1) p q))
      (by simp only [reflectQ,conjJ,l]) (by simp only [reflectQ,conjJ,r])

end Seeker.Coupling
