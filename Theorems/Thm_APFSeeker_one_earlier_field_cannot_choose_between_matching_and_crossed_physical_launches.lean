/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_one_earlier_field_cannot_choose_between_matching_and_crossed_physical_launches
title: Different words and different marks still cannot select the two joint answers from one earlier grid
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: Different words and different marks still cannot select the two joint answers from one earlier grid. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_before_field_fixes_both_flight_lengths_and_the_prepared_field_up_to_one_turn

set_option autoImplicit false

namespace Seeker.Source242

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond swapJ openAt openSecondAt)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Coupling (height)
open Seeker.Fork240 Seeker.Source241

theorem matching (C : NNReal) (hc : 1 ≤ C) (i j : Bool) {s : Room}
    (eq : Return.cls C s = Return.cls C (cross i j)) :
    opposed (s.1.2 site site) ↔ i = j := by
  have ask := sameAt C eq (.cons (TurnWriter.writer site) query)
  rw [againTest C hc,againTest C hc] at ask
  rw [not_iff_not.mp ask]
  change opposed (onlyAtJ site site (factors i j) site site) ↔ _
  cases i <;> cases j <;> simp [opposed,onlyAtJ,factors,pairOf,TwoWays.cmul]

theorem earlier (C : NNReal) (hc : 1 ≤ C) {g : Ctx} (u : Word Fr g gTwo)
    {x : St g} {y : Room} (run : Executes step u x y) (i j : Bool)
    (eq : Return.cls C y = Return.cls C (cross i j)) :
    ∃ n m, edge n (transpose x.1.2) ∧ edge m x.1.2 ∧
      phaseOf y.1.2 (route n m g.1 x.1.2) ∧
      (opposed (route n m g.1 x.1.2 site site) ↔ i = j) := by
  obtain ⟨blank,left,right⟩ := edges C hc i j eq
  obtain ⟨n,m,l,r,t,_⟩ := recover u run blank left right
  exact ⟨n,m,l,r,t,(phaseOpposed t).symm.trans (matching C hc i j eq)⟩

/-- Both starting pairs of clocks must agree. Mark memories, operators and
intermediate words may all differ. The result only compares successful runs. -/
theorem oneAnswer (C : NNReal) (hc : 1 ≤ C)
    {g h : Ctx} (u : Word Fr g gTwo) (v : Word Fr h gTwo)
    {x : St g} {y : St h} {z t : Room}
    (clocks : g.1 = h.1) (grid : x.1.2 = y.1.2)
    (i j k l : Bool) (a : Executes step u x z) (b : Executes step v y t)
    (ez : Return.cls C z = Return.cls C (cross i j))
    (et : Return.cls C t = Return.cls C (cross k l)) :
    (i = j ↔ k = l) := by
  obtain ⟨n,m,left,right,_,p⟩ := earlier C hc _ a _ _ ez
  obtain ⟨r,s,left',right',_,q⟩ := earlier C hc _ b _ _ et
  rw [grid] at left right p
  rw [clocks,uniqueEdge left left',uniqueEdge right right'] at p
  exact p.symm.trans q

end Seeker.Source242
