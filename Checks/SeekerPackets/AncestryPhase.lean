import AncestryTransfer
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
namespace Seeker.Ancestry


def quarter (x : Amp) : Amp := (-x.2,x.1)
def sparse (a b c d : Amp) (i j : Bool) : TwoWays.Joint2 :=
  (if i then ⟨a.1,a.2,0,0⟩ else ⟨0,0,b.1,b.2⟩,
   if j then ⟨0,0,d.1,d.2⟩ else ⟨c.1,c.2,0,0⟩)

theorem quarterSquare (x : Amp) : quarter (quarter x) = -x := by
  apply Prod.ext <;> simp [quarter]

theorem chosen (i j : Bool) :
    sparse (0,-2) (-2,0) (2,0) (0,-2) i j = ports i j := by
  cases i <;> cases j <;> rfl

theorem twoDark (a b c d : Amp) :
    (observed (sparse a b c d true false) = zeroJ ∧
      observed (sparse a b c d false true) = zeroJ) ↔
    c = quarter a ∧ d = quarter b := by
  simp only [sparse,if_true,Bool.false_eq_true,if_false,cancellation]
  simp [quarter,Prod.ext_iff]
  omega

theorem extraCondition (a b c d : Amp)
    (h : c = quarter a ∧ d = quarter b) :
    (opposite (observed (sparse a b c d true true)) ↔ a = d) ∧
    (opposite (observed (sparse a b c d false false)) ↔ a = d) := by
  rcases h with ⟨rfl,rfl⟩
  simp only [sparse,if_true,Bool.false_eq_true,if_false,opposition,quarter,Prod.ext_iff]
  omega

theorem allCalibrations (a b c d : Amp) :
    (observed (sparse a b c d true false) = zeroJ ∧
     observed (sparse a b c d false true) = zeroJ ∧
     opposite (observed (sparse a b c d true true))) ↔
    b = -quarter a ∧ c = quarter a ∧ d = a := by
  rw [← and_assoc,twoDark]
  constructor
  · rintro ⟨h,k⟩
    have w := (extraCondition a b c d h).1.mp k
    refine ⟨?_,h.1,w.symm⟩
    rw [w,h.2,quarterSquare,neg_neg]
  · rintro ⟨eb,ec,ed⟩
    subst b
    subst c
    subst d
    have h : quarter a = quarter a ∧ a = quarter (-quarter a) := by
      apply And.intro rfl
      apply Prod.ext <;> simp [quarter]
    exact ⟨h,(extraCondition _ _ _ _ h).1.mpr rfl⟩

theorem diagonal (a b c d : Amp) :
    (observed (sparse a b c d true true) = zeroJ ↔ a = 0 ∧ d = 0) ∧
    (observed (sparse a b c d false false) = zeroJ ↔ b = 0 ∧ c = 0) := by
  simp only [sparse,if_true,Bool.false_eq_true,if_false,cancellation]
  simp [Prod.ext_iff]
  omega

end Seeker.Ancestry
