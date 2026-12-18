/-
APF Foundation Ledger — private research, Seeker 278
name: APFSeeker_a_paid_mark_still_separates_the_orders_after_every_common_flight_on_the_second_way
title: The two orders remain distinguishable by a paid mark after any number of second way flights with identical traveling fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and the original joined world, held pair and clock laps on master d43787a4.
statement: The two orders remain distinguishable by a paid mark after any number of second way flights with identical traveling fields. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_HeldOrderDistinguishedByTheMarkAndInvisibleToAllGridWords
import Theorems.Thm_APFSeeker_every_grid_test_of_the_two_orders_has_the_same_result_at_the_full_prefix_price

set_option autoImplicit false

namespace Seeker.Way278

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

/-- At each return of the second clock only the field has moved. Check every member. -/
theorem flyPaid (h : served C hr b w s a) (n : ℕ) :
    served C hr b (w.append (laps101 n)) (room101 n s) a := by
  have task : Seeker.Return.satisfies C hr (room101 n s) := by
    intro t ht
    have ok := h.1.2.2.1 t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    change d.val s = true at ok
    change d.val (room101 n s) = true
    rcases Finset.mem_insert.mp hd with e | e
    · subst d
      exact ok
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp e
      exact ok
  have cost : charge (laps101 n) ⊆ keys := by
    rw [lapCharge101]
    exact Finset.empty_subset _
  exact ⟨addRun C hr b _ _ _ _ h.1 (lapRun101 n s) cost task,h.2⟩

theorem flightEq (x y : Room) (e : x.1 = y.1) (n : ℕ) :
    (room101 n x).1 = (room101 n y).1 :=
  common (laps101 n) e (lapRun101 n x) (lapRun101 n y)

theorem origin (s : Room) : (mirror (jRoom s)).1 = (jRoom (mirror s)).1 :=
  Eq.refl s.1

theorem retained {u v : LocalWord} {x y : Room}
    (l : served C hr b u x (spin (jPhase (0,0))))
    (r : served C hr b v y (jPhase (spin (0,0))))
    (E : x.1 = y.1) : Distinction C hr b u v x y := by
  have pos : opens (spin (jPhase (0,0))) := rfl
  have neg : ¬ opens (jPhase (spin (0,0))) := Bool.false_ne_true
  exact ⟨l,r,E,(fixedRead l).2.1 pos,fun e => neg ((fixedRead r).1.mp e),
    (fixedRead r).2.2,fun {_} p => paidDomain l.1 r.1 E p,
    fun {_} p {_ _} ex ey => common p E ex ey⟩

theorem orders (h : served C hr b w s (0,0)) (n : ℕ) :
    Distinction C hr b (((jPath w).append mirrorWord).append (laps101 n))
      ((jPath (w.append mirrorWord)).append (laps101 n))
      (room101 n (mirror (jRoom s))) (room101 n (jRoom (mirror s))) :=
  retained (flyPaid (mirrorPaid (jPaid h)) n) (flyPaid (jPaid (mirrorPaid h)) n)
    (flightEq _ _ (origin s) n)

end Seeker.Way278
