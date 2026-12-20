/-
APF Foundation Ledger — private research, Seeker 278
name: APFSeeker_the_common_grid_of_both_orders_reaches_the_extreme_of_every_aligned_flight
title: After the very same start and settling the order test survives on a field with nonzero outward support
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and the original joined world, held pair and clock laps on master d43787a4.
statement: After the very same start and settling the order test survives on a field with nonzero outward support. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_paid_mark_still_separates_the_orders_after_every_common_flight_on_the_second_way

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

open Seeker.Derivation (flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Radius102 (sharp visible)
variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

/-- Both histories are extensions of the very same original word and settling.
    Keep the source grid literal during calibration. -/
theorem calibrate (h : served C hr b w s a) :
    ∃ d : LocalWord, ∃ t, served C hr b (w.append d) t (0,0) ∧ t.1 = s.1 := by
  have left {p q : Fin 4} (e : served C hr b w s (p,q)) :
      ∃ d : LocalWord, ∃ t, served C hr b (w.append d) t (0,q) ∧ t.1 = s.1 := by
    fin_cases p
    · exact ⟨.nil _,s,by rw [Word.append_nil]; exact e,rfl⟩
    · have done := firstPaid (firstPaid (firstPaid e))
      rw [Word.append_assoc,Word.append_assoc] at done
      exact ⟨_,_,done,rfl⟩
    · have done := firstPaid (firstPaid e)
      rw [Word.append_assoc] at done
      exact ⟨_,_,done,rfl⟩
    · exact ⟨_,_,firstPaid e,rfl⟩
  rcases a with ⟨p,q⟩
  obtain ⟨d,t,e,g⟩ := left h
  fin_cases q
  · exact ⟨d,t,e,g⟩
  · have done := secondPaid (secondPaid (secondPaid e))
    rw [Word.append_assoc,Word.append_assoc,Word.append_assoc] at done
    exact ⟨_,_,done,g⟩
  · have done := secondPaid (secondPaid e)
    rw [Word.append_assoc,Word.append_assoc] at done
    exact ⟨_,_,done,g⟩
  · have done := secondPaid e
    rw [Word.append_assoc] at done
    exact ⟨_,_,done,g⟩


theorem sweepGrid (m : List (Fin 8)) (s : Room) : (Seeker.Return.settle m s).1 = s.1 := by
  induction m generalizing s with
  | nil => rfl
  | cons i m ih =>
    rw [Seeker.Return.settle,ih]
    rfl

theorem homeGrid : home.1 = (flatFinish named83).1 :=
  sweepGrid Seeker.Return.order _

theorem front (h : HeldGrid138.OriginalRun C hr b 0) (e : s.1 = home.1) (n : ℕ) :
    sharp (room101 n s).1.2 (3*(n:ℤ)) ∧
    (0 < n → visible (room101 n s).1.2 (3*(n:ℤ))) := by
  have base : flatFinish named83 ∈ Lineage092.served92 C hr (launch b) :=
    ⟨launch b,rfl,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1⟩
  have f := Radius102.height102 C hr _ _ base n .first
  change sharp (room101 n (flatFinish named83)).1.2 (3*(n:ℤ)+0) ∧
    (0 < 3*(n:ℤ)+0 → visible (room101 n (flatFinish named83)).1.2 (3*(n:ℤ)+0)) at f
  rw [add_zero] at f
  rw [flightEq _ _ (e.trans homeGrid) n]
  exact ⟨f.1,fun hn => f.2 (by omega)⟩

end Seeker.Way278
