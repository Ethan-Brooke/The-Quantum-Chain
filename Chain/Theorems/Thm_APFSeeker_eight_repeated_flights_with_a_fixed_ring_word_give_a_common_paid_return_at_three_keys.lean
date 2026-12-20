/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_eight_repeated_flights_with_a_fixed_ring_word_give_a_common_paid_return_at_three_keys
title: Eight repeated flights with a fixed ring word give a common paid return at three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: Eight repeated flights with a fixed ring word give a common paid return at three keys. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_rings_and_the_forward_flight_can_be_applied_in_either_order_without_losing_a_distinction
import Definitions.Def_APFSeeker_TheRepeatedFlightWordAndItsPaidContinuationAtEachOfTheThreeClockPositions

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

theorem repeatBase (h : base C hr b w s a) (t : List Move) (k : ℕ) :
    ∃ v : LocalWord, base C hr b v ((run t)^[k] s) ((turns t)^[k] a) := by
  induction k with
  | zero => exact ⟨w,h⟩
  | succ k ih =>
    obtain ⟨v,j⟩ := ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨_,moveBase j t⟩

theorem repetitions (h : base C hr b w s a) (t : List Move) (n r k : ℕ) :
    served C hr b ((w.append (laps101 n)).append (repeatWord t r k))
      (room101 (n+k*r) ((run t)^[k] s)) ((turns t)^[k] a) := by
  induction k with
  | zero =>
    simpa only [repeatWord,Word.append_nil,Nat.zero_mul,Nat.add_zero,Function.iterate_zero_apply]
      using reach h n
  | succ k ih =>
    have f := runPaid (Way278.flyPaid ih r) t
    rw [roomAdd101,commute] at f
    rw [repeatWord,← Word.append_assoc,← Word.append_assoc,Nat.succ_mul,← Nat.add_assoc,
        Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact f

theorem eight (hc : 1 ≤ C) (h : base C hr b w s a) (t : List Move) (n r : ℕ) :
    let x := room101 (n+8*r) ((run t)^[8] s)
    served C hr b ((w.append (laps101 n)).append (repeatWord t r 8)) x a ∧
    (residual C x = image C s n ↔ r = 0 ∨ cap C gTwo < 4) := by
  have k := repetitions h t n r 8
  obtain ⟨v,f⟩ := repeatBase h t 8
  rw [Own281.eightRuns] at f k
  refine ⟨k,?_⟩
  change image C ((run t)^[8] s) (n+8*r) = image C s n ↔ _
  rw [completeIff hc f h, and_iff_right rfl]
  unfold sameDepth
  rw [and_iff_left (show (n+8*r)%2 = n%2 by omega)]
  exact or_congr (by omega) Iff.rfl

theorem noFurther (hc : 1 ≤ C) (h : base C hr b w s a) (large : 4 ≤ cap C gTwo)
    (t : List Move) (n r : ℕ) (p : 0 < r) :
    residual C (run t (room101 (n+r) s)) ≠ image C s n := by
  rw [commute]
  intro e
  rcases ((completeIff hc (moveBase h t) h (n+r) n).mp e).2 with f | ⟨f,_⟩
  · omega
  · exact (not_lt_of_ge large) f

end Seeker.Flight290
