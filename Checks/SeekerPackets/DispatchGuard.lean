import FieldChain
import FieldPolicy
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
namespace Seeker.Dispatch


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open APFOne.RelativeRecombination (shifted secondKnock original_second_knock_executes)
abbrev Room := St gTwo

def pins (s : Room) : D := (value (s.2.1 0),value (s.2.1 1))
def against (x y : D) : D := (x.1 == y.1,x.2 == y.2)
def code (s : Room) := against (pins s) (rightD s)
def reference (x : D) : D := (!x.2,!x.1)
def spool (u v : Expr) : Wire twoModulators.dims :=
  (fun i => if i.val = 0 then u else v, fun j => .var (2+j.val))
def draw (u v : Expr) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (spool u v))
def load : Fr gTwo gTwo := draw (.cross (.var 19)) (.cross (.var 15))
def preset (s : Room) := act load s
def target (d : Bool) (i : ℕ) : Expr := if d then .var i else .cross (.var i)
def testWire (d : D) := draw (eqWire (.var 0) (target d.1 15)) (eqWire (.var 1) (target d.2 19))
def painted (d : D) (s : Room) := act (testWire d) s
def undone (d : D) (s : Room) := painted d (painted d s)
def guard (d : D) : Word Fr gTwo gTwo :=
  .cons (testWire d) (.cons (sense true) (.cons (sense false) (.single (testWire d))))

theorem internal (u v : Expr) (s : Room) : (act (draw u v) s).2.2 = s.2.2 := by
  funext j
  exact APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell twoModulators.dims s.2 j

theorem init (s : Room) : pins (preset s) = reference (rightD s) ∧
    (preset s).1 = s.1 ∧ (preset s).2.2 = s.2.2 := ⟨rfl,rfl,internal _ _ s⟩

theorem transform (d : D) (s : Room) :
    pins (painted d s) = against (code s) d := by
  have e (x y z : Bool) : (x == (if z then y else !y)) = ((x == y) == z) := by
    cases x <;> cases y <;> cases z <;> rfl
  have t (z : Bool) (i : ℕ) : bit (target z i) s = if z then bit (.var i) s else !bit (.var i) s := by
    cases z <;> rfl
  change (bit (eqWire (.var 0) (target d.1 15)) s,bit (eqWire (.var 1) (target d.2 19)) s) = _
  rw [eqBit,eqBit,t,t,e,e]
  rfl

theorem undonePins (d : D) (s : Room) :
    pins (undone d s) = pins s ∧ (undone d s).2.2 = s.2.2 ∧ (undone d s).1 = s.1 := by
  refine ⟨?_,(internal _ _ (painted d s)).trans (internal _ _ s),rfl⟩
  have e (x y z : D) : against (against (against (against x y) z) y) z = x := by
    have b (a b c : Bool) : ((((a == b) == c) == b) == c) = a := by
      cases a <;> cases b <;> cases c <;> rfl
    exact Prod.ext (b _ _ _) (b _ _ _)
  rw [undone,transform,code,transform,code,show rightD (painted d s) = rightD s from rfl,e]

theorem guardIff (d : D) (s t : Room) :
    Executes step (guard d) s t ↔ d = code s ∧ t = undone d s := by
  have check : (runs (sense true) (painted d s) ∧ runs (sense false) (painted d s)) ↔
      d = code s := by
    change ((pins (painted d s)).1 = true ∧ (pins (painted d s)).2 = true) ↔ _
    rw [transform]
    simp only [against,beq_iff_eq,Prod.ext_iff]
    exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨x,rfl⟩,_,⟨y,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    exact ⟨check.mp ⟨x,y⟩,rfl⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨x,y⟩ := check.mpr h
    exact ⟨_,⟨trivial,rfl⟩,_,⟨x,rfl⟩,_,⟨y,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

end Seeker.Dispatch
