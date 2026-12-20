/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_the_two_rings_and_the_forward_flight_can_be_applied_in_either_order_without_losing_a_distinction
title: The two rings and the forward flight can be applied in either order without losing a distinction
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: The two rings and the forward flight can be applied in either order without losing a distinction. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_shared_flight_preserves_and_reflects_the_entire_paid_comparison

set_option autoImplicit false

namespace Seeker.Flight290

open LawsOfForm APFPaper1.Continuation APFPaper6
open APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101 roomAdd101)
open Seeker.Contact (Memory)
open Seeker.Cells151 (residual residualIff)
open Seeker.Frame194
open Seeker.Reuse116
open Seeker.Radius102 (distinguish102 probeKey test elapsed)
open Seeker.Lineage092 (served92)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w v : LocalWord} {s z : Room}
variable {a d : Pair}

open Seeker.Own281 (Move turns spell run stepRoom runGrid runPaid)

theorem moveBase (h : base C hr b w s a) (t : List Move) :
    base C hr b (w.append (spell t)) (run t s) (turns t a) :=
  ⟨runPaid h.1 t,(runGrid t s).trans h.2⟩

theorem commute (t : List Move) (n : ℕ) (x : Room) :
    run t (room101 n x) = room101 n (run t x) := by
  induction t with
  | nil => rfl
  | cons m t ih =>
    rw [run,ih,run]
    cases m with
    | knock => rfl
    | exch =>
      simp only [stepRoom]
      split <;> rfl

theorem bothOrders (h : base C hr b w s a) (t : List Move) (n : ℕ) :
    served C hr b ((w.append (spell t)).append (laps101 n))
      (room101 n (run t s)) (turns t a) ∧
    served C hr b ((w.append (laps101 n)).append (spell t))
      (room101 n (run t s)) (turns t a) := by
  refine ⟨reach (moveBase h t) n,?_⟩
  rw [← commute]
  exact runPaid (reach h n) t

theorem preserve (hc : 1 ≤ C) (h : base C hr b w s a) (k : base C hr b v z d)
    (n m r : ℕ) (t : List Move) :
    residual C (run t (room101 (n+r) s)) = residual C (run t (room101 (m+r) z)) ↔
      image C s n = image C z m := by
  rw [commute,commute]
  change image C (run t s) (n+r) = image C (run t z) (m+r) ↔ _
  rw [completeIff hc (moveBase h t) (moveBase k t),completeIff hc h k,
    shift,(Own281.injective t).eq_iff]

end Seeker.Flight290
