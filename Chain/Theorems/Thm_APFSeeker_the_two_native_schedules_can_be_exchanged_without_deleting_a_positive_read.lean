/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_the_two_native_schedules_can_be_exchanged_without_deleting_a_positive_read
title: A physical exchange of native schedules with exact book, actual memory and relative common turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: A physical exchange of native schedules with exact book, actual memory and relative common turn. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_all_mark_reads_and_coupled_knocks_run_in_order_on_any_grid
import Theorems.Thm_APFSeeker_the_grid_path_retains_every_field_guard_and_accounts_for_every_missing_turn

set_option autoImplicit false

namespace Seeker.Cross261

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

theorem keepBook (n : ℕ) (G : TiedGrid.St) : (shift^[n] G).1 = G.1 := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih => exact ih (shift G)

theorem ledger (u v : W) :
    charge (splice u v) = charge (gridPath gTwo.2 u) ∪ charge (markPath gTwo.1 v) ∧
    charge (splice u v) ⊆ charge u ∪ charge v ∧
    charge (splice u u) = charge u := by
  rw [splice,splice,charge_append,charge_append]
  exact ⟨rfl,Finset.union_subset_union (gridCost _ _) (markCost _ _),costs _ _ _⟩

theorem exchange (u v : W) {x y a b : Room}
    (g : Executes step u x a) (m : Executes step v y b) :
    ∃ z, Executes step (splice u v) (mix x y) z ∧
      z.1.1 = a.1.1 ∧ z.2 = b.2 ∧ balance u v a b z ∧
      (turns u = turns v → z = mix a b) := by
  obtain ⟨F,p,h⟩ := gridGo gTwo.2 u g y.2
  have q := marksGo gTwo.1 v m F
  refine ⟨(shift^[turns v] F,b.2),(executes_append step _ _ _ _).mpr ⟨_,p,q⟩,?_,rfl,?_,?_⟩
  · exact (keepBook _ F).trans ((keepBook (turns u) F).symm.trans (congrArg Prod.fst h))
  · refine Prod.ext ?_ rfl
    change shift^[turns u] (shift^[turns v] F) = shift^[turns v] a.1
    rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,h]
  · intro k
    exact Prod.ext (k ▸ h : shift^[turns v] F = a.1) rfl

theorem sorted (u : W) {x y : Room} (e : Executes step u x y) :
    Executes step (splice u u) x y ∧ charge (splice u u) = charge u := by
  obtain ⟨z,p,_,_,_,k⟩ := exchange u u e e
  have eq : z = y := k rfl
  subst z
  exact ⟨p,(ledger u u).2.2⟩

end Seeker.Cross261
