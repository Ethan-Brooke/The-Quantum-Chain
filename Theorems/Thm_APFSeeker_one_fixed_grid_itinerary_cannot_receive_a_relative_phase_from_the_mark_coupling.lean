/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_one_fixed_grid_itinerary_cannot_receive_a_relative_phase_from_the_mark_coupling
title: A common initial field and grid itinerary give identical field futures even with different mark operations
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: A common initial field and grid itinerary give identical field futures even with different mark operations. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_grid_path_retains_every_field_guard_and_accounts_for_every_missing_turn

set_option autoImplicit false

namespace Seeker.Field317

open APFPaper1.Continuation APFOne
open Seeker.Dispatch (Room)
open Seeker.Contact (Memory)
open Seeker.Return (cls)
open Seeker.Cross261

/-- Compare the actual two completed grids with a common mark context. -/
theorem commonGrid (C : NNReal) (u v : Word Fr gTwo gTwo) {x y a b : Room}
    (source : x.1 = y.1) (path : gridPath gTwo.2 u = gridPath gTwo.2 v)
    (eu : Executes step u x a) (ev : Executes step v y b) (m : Memory) :
    cls C (a.1,m) = cls C (b.1,m) := by
  obtain ⟨f,ef,ha⟩ := gridGo gTwo.2 u eu m
  obtain ⟨g,eg,hb⟩ := gridGo gTwo.2 v ev m
  rw [source,path] at ef
  have eq : (f,m) = (g,m) :=
    (Pair083.reached83 _ ef).symm.trans (Pair083.reached83 _ eg)
  have fg : f = g := congrArg Prod.fst eq
  subst g
  rw [← ha,← hb]
  exact (sameClass C (turns u) (f,m)).trans (sameClass C (turns v) (f,m)).symm

end Seeker.Field317
