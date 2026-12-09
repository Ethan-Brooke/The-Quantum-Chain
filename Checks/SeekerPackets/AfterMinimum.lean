import AfterTrial
import GridInterface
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
namespace Seeker.After


open GridInterface (Blank Motion Motions prefix_before_first)
def splitField (F : JField) := ∃ f g, F = pairF f g

theorem coupledStep (f g : Field) :
    turnField (pairF f g) = pairF (fun p => turnInPlace uTurn (f p)) g := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,pairF,TwoWays.pairOf,TwoWays.cmul] <;> ring

theorem motionKeeps {g h : Ctx} (a : Fr g h) (x : St g)
    (m : Motion a) (split : splitField x.1.2) : splitField (act a x).1.2 := by
  obtain ⟨u,v,e⟩ := split
  cases a with
  | marks => exact ⟨u,v,e⟩
  | knockBoth =>
    change splitField (turnField x.1.2)
    rw [e,coupledStep]
    exact ⟨_,_,rfl⟩
  | grid _ a =>
    cases a with
    | tick1 =>
      simp only [act,TiedGrid.act,e,the_rule_for_the_first_way_carries_a_pair_as_a_pair]
      exact ⟨_,_,rfl⟩
    | tick2 =>
      simp only [act,TiedGrid.act,e,the_rule_for_the_second_way_carries_a_pair_as_a_pair]
      exact ⟨_,_,rfl⟩
    | rd | rdPair | mk | mkPair => exact False.elim m

theorem preserve {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (go : Executes step w x y) (moves : Motions w)
    (split : splitField x.1.2) : splitField y.1.2 := by
  induction w with
  | nil => cases go; exact split
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := go
    exact ih rest moves.2 (motionKeeps f _ moves.1 split)

theorem cannotFit (w : Word Fr gTwo gTwo) {x y : St gTwo} (i : Bool)
    (blank : Blank x) (split : splitField x.1.2) (go : Executes step w x y)
    (fresh : y.1.1 (pairKey site) = false) (atHome : y.1.2 home home = ports i i) :
    ¬ charge w ⊆ resource gTwo protocol.val := by
  intro paid
  rw [bill] at paid
  have moves := (prefix_before_first w blank paid go fresh).1
  obtain ⟨f,g,e⟩ := preserve w go moves split
  rw [e] at atHome
  exact (exactProduct i i).mp ⟨f home,g home,atHome.symm⟩ rfl

theorem minimumFour (w : Word Fr gTwo gTwo) {x y : St gTwo} (i : Bool)
    (blank : Blank x) (split : splitField x.1.2) (go : Executes step w x y)
    (fresh : y.1.1 (pairKey site) = false) (atHome : y.1.2 home home = ports i i) :
    4 ≤ calibration gTwo (charge (w.append run)) := by
  have out := cannotFit w i blank split go fresh atHome
  rw [charge_append]
  have strict : resource gTwo protocol.val ⊂ charge w ∪ resource gTwo protocol.val :=
    ⟨Finset.subset_union_right,fun e => out (Finset.Subset.trans Finset.subset_union_left e)⟩
  have k := Finset.card_lt_card strict
  have e := ServingMotion.exact_bill site
  rw [← bill] at e
  unfold calibration at e ⊢
  have eq : (resource gTwo protocol.val).card = 3 := by exact_mod_cast e
  rw [eq] at k
  change 4 ≤ ((charge w ∪ resource gTwo protocol.val).card : NNReal)
  exact_mod_cast (show 4 ≤ (charge w ∪ resource gTwo protocol.val).card from k)

theorem seedProduct (m : Memory) : splitField (common m).1.2 := by
  exact ⟨MarkGrid.onlyAt home ⟨1,0,0,1⟩,MarkGrid.onlyAt home ⟨0,-2,-2,0⟩,
    (pointPair _ _).symm⟩

end Seeker.After
