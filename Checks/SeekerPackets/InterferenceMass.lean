import RawSelector
import OrderFork
import OrderGate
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
namespace Seeker.Interference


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

open APFOne.RawSelector (mass Sparse Loc tick_mass)
open APFPaper6.TwoWaysGrid (swapJ)
noncomputable section
/-- These private support helpers are adapted from APFOne.RawSelector. -/
private def motion (k : Fin 3) : V3 ≃ V3 where
  toFun := MarkGrid.behind k
  invFun := MarkGrid.ahead k
  left_inv p := by rcases p with ⟨a,b,c⟩; fin_cases k <;> simp [MarkGrid.ahead,MarkGrid.behind]
  right_inv p := by rcases p with ⟨a,b,c⟩; fin_cases k <;> simp [MarkGrid.ahead,MarkGrid.behind]

private def shift (way : Bool) (k : Fin 3) : Loc ≃ Loc :=
  if way then (motion k).prodCongr (Equiv.refl _) else (Equiv.refl _).prodCongr (motion k)

private theorem sparse_tick {F : JField} (h : Sparse F) (way : Bool) (k : Fin 3) :
    Sparse (RawSelector.tick way k F) := by
  let e := shift way k
  apply ((h.preimage e.injective.injOn).union (h.preimage e.symm.injective.injOn)).subset
  intro z nz
  by_contra absent
  change ¬ (F (e z).1 (e z).2 ≠ zeroJ ∨ F (e.symm z).1 (e.symm z).2 ≠ zeroJ) at absent
  push Not at absent
  obtain ⟨l,r⟩ := absent
  apply nz
  cases way with
  | false =>
    change F z.1 (MarkGrid.behind k z.2) = zeroJ at l
    change F z.1 (MarkGrid.ahead k z.2) = zeroJ at r
    simp [RawSelector.tick,tickSecond,MarkGrid.tickField,MarkWorld.relay,l,r,zeroJ]
  | true =>
    change F (MarkGrid.behind k z.1) z.2 = zeroJ at l
    change F (MarkGrid.ahead k z.1) z.2 = zeroJ at r
    simp [RawSelector.tick,tickFirst,MarkGrid.tickField,swapJ,MarkWorld.relay,l,r,zeroJ]


theorem triple (b : Bool) {F : JField} (hf : Sparse F) :
    Sparse (fieldStep b F) ∧ mass (fieldStep b F) = 8 * mass F := by
  have h1 := sparse_tick hf (!b) 1
  have h2 := sparse_tick h1 (!b) 2
  have h3 := sparse_tick h2 (!b) 0
  have hm := tick_mass hf (!b) 1
  have hn := tick_mass h1 (!b) 2
  have ho := tick_mass h2 (!b) 0
  rw [hn,hm] at ho
  cases b <;> refine ⟨h3,ho.trans ?_⟩ <;> ring

theorem sixMass (b : Bool) {F : JField} (hf : Sparse F) :
    mass (sixAt b F) = 64 * mass F := by
  obtain ⟨h,e⟩ := triple b hf
  have eq : sixAt b F = fieldStep true (fieldStep b F) := by cases b <;> rfl
  rw [eq,(triple true h).2,e]
  ring

theorem atCut (s : Room) (live : Live s) (b : Bool) :
    mass (midwayAt s b).1.2 = 64 * mass s.1.2 := by
  apply sixMass b (F := s.1.2)
  obtain ⟨_,_,j,loc,_⟩ := live
  rw [loc]
  apply (Set.finite_singleton ((site,site) : Loc)).subset
  rintro ⟨p,q⟩ hn
  by_cases e : p = site ∧ q = site
  · exact Prod.ext e.1 e.2
  · exact False.elim (hn (if_neg e))

end
end Seeker.Interference
