/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_any_executed_word_ending_in_the_designated_occupant_only_uses_the_original_keys
title: The exact occupant excludes every extra retained key even at higher capacity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: The exact occupant excludes every extra retained key even at higher capacity. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_original_grid_entry_can_be_queried_from_the_aligned_cut_at_one_address

set_option autoImplicit false

namespace Seeker.Source241

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Fork240

theorem sameAt (C : NNReal) {s t : Room} (eq : Return.cls C s = Return.cls C t)
    {g : Ctx} (u : Word Fr gTwo g) :
    InClass C gTwo s ⟨g,u⟩ ↔ InClass C gTwo t ⟨g,u⟩ := by
  let ask : APFB01.PhysicalState (InClass C gTwo) → Prop :=
    Quot.lift (fun x : Room => InClass C gTwo x ⟨g,u⟩)
      (by intro x y e; exact congrFun e _)
  exact iff_of_eq (congrArg ask eq)

theorem exactBook (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {z : Room}
    (reached : Return.cls C z = (alignTwo C hr site).carrier) :
    ∀ r, z.1.1 r = true ↔ r = TiedGrid.pairRec (0,0) site false := by
  intro r
  obtain ⟨g,w,_,test⟩ := observe C hc r
  rw [← test z,sameAt C (t := occTwo site) reached w,test]
  exact decide_eq_true_iff

theorem noExtra (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x z : Room}
    (w : Word Fr gTwo gTwo) (run : Executes step w x z)
    (reached : Return.cls C z = (alignTwo C hr site).carrier) :
    charge w ⊆ keys := by
  intro r pay
  rw [keys,ServingMotion.original_records]
  cases r with
  | inl k =>
    have lit := (First224.bookLaw w run k).mpr (Or.inr pay)
    have eq := (exactBook C hc hr reached k).mp lit
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨k,Finset.mem_singleton.mpr eq,rfl⟩)
  | inr i =>
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

end Seeker.Source241
