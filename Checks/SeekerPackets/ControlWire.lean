import ReturnContrast
import ReturnSeries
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
namespace Seeker.Control


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

def choose (c a b : Expr) : Expr := .beside (both c a) (both (.cross c) b)
theorem bitChoose (s : St gTwo) (c a b : Expr) :
    bit (choose c a b) s = if bit c s then bit a s else bit b s := by
  change (!((!bit c s) || (!bit a s)) || !((!!bit c s) || (!bit b s))) = _
  cases bit c s <;> cases bit a s <;> cases bit b s <;> rfl

def controlled : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    choose (.var 2) (knockSecondWire.2 j) (.var (2+j.val)))
def pulse : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators controlled)
def respond (s : St gTwo) := act pulse s
def model (s : St gTwo) : Memory := if (L s).1 then knockSecond s.2 else s.2

theorem cellLaw (s : St gTwo) (j : Fin 18) :
    value ((respond s).2.2 j) = value ((model s).2 j) := by
  change bit (choose (.var 2) (knockSecondWire.2 j) (.var (2+j.val))) s = _
  rw [bitChoose]
  have old : bit (.var (2+j.val)) s = value (s.2.2 j) :=
    congrArg value (APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell twoModulators.dims s.2 j)
  have next : bit (knockSecondWire.2 j) s = value ((knockSecond s.2).2 j) :=
    congrArg (fun z : Memory => value (z.2 j))
      (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two s.2).2
  rw [old,next,show bit (.var 2) s = (L s).1 from rfl,model]
  cases (L s).1 <;> rfl

theorem onRings (s : St gTwo) :
    L (respond s) = L s ∧
    R (respond s) = if (L s).1 then
      readsCell (APFMark.Inside.knockIn APFMark.Inside.cellIn (secondOf s.2)) else R s := by
  have a : L (respond s) = readsCell (firstOf (model s)) := by
    apply Prod.ext
    · exact cellLaw s 0
    · funext i
      exact cellLaw s ⟨i.succ.val,by omega⟩
  have b : R (respond s) = readsCell (secondOf (model s)) := by
    apply Prod.ext
    · exact cellLaw s 9
    · funext i
      exact cellLaw s ⟨i.succ.val+9,by omega⟩
  have k := APFMark.Wired.a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part s.2
  rw [a,b,model]
  cases (L s).1
  · exact ⟨rfl,rfl⟩
  · simp only [if_true,k.1,k.2]
    exact ⟨rfl,trivial⟩

theorem signedAction (s : St gTwo) (r : held (R s)) :
    held (R (respond s)) ∧ leftD (respond s) = leftD s ∧
    rightD (respond s) = if (L s).1 then J (rightD s) else rightD s := by
  have t := APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs (secondOf s.2) r
  change _ ∧ readD (L (respond s)) = _ ∧ readD (R (respond s)) = _
  rw [(onRings s).1,(onRings s).2]
  cases (L s).1
  · exact ⟨r,rfl,rfl⟩
  · exact ⟨t.1,rfl,Prod.ext t.2.1 t.2.2⟩

end Seeker.Control
