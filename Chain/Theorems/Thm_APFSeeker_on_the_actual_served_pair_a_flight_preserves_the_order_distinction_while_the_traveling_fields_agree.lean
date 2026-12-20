/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_on_the_actual_served_pair_a_flight_preserves_the_order_distinction_while_the_traveling_fields_agree
title: On the actual served pair a flight preserves the order distinction while the traveling fields agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: On the actual served pair a flight preserves the order distinction while the traveling fields agree. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_eight_repeated_flights_with_a_fixed_ring_word_give_a_common_paid_return_at_three_keys
import Theorems.Thm_APFSeeker_the_advancing_address_is_available_after_the_longer_flight_exactly_when_the_complete_history_fits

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

open Seeker.Own281 (Move turns spell run runGrid)
open Seeker.Time185 Seeker.Source279 Seeker.Orient283

theorem orders (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    ∃ (u v : LocalWord) (x y : Room),
      Way278.Distinction C hr b u v x y ∧
      base C hr b u x (0,3) ∧ base C hr b v y (3,0) ∧
      ∀ (n : ℕ) (t : List Move),
        let p := run t (room101 n x)
        let q := run t (room101 n y)
        served C hr b ((u.append (laps101 n)).append (spell t)) p (turns t (0,3)) ∧
        served C hr b ((v.append (laps101 n)).append (spell t)) q (turns t (3,0)) ∧
        p.1 = q.1 ∧ residual C p ≠ residual C q := by
  obtain ⟨first,_,_,_,g,o⟩ := Way278.named C hc hr b
  have f := (o 0).1
  refine ⟨first,_,_,_,_,f,⟨f.1,g⟩,⟨f.2.1,g⟩,fun n t => ?_⟩
  have left := Own281.runPaid (Way278.flyPaid f.1 n) t
  have right := Own281.runPaid (Way278.flyPaid f.2.1 n) t
  refine ⟨left,right,?_,?_⟩
  · dsimp only
    rw [runGrid,runGrid]
    exact Way278.flightEq _ _ f.2.2.1 n
  · intro e
    have bad : ((0,3) : Pair) = (3,0) :=
      Own281.injective t (Frame194.recover left right e)
    exact absurd bad (by decide)

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    let w := (((startLeg 0 0).append resetWord).append (laps101 0)).append both
    let s := next (room101 0 (source home))
    base C hr b w s (1,1) ∧
    ∀ i j : Fin 4, ∃ (u : LocalWord) (x : Room),
      base C hr b (w.append u) x (i,j) ∧
      (∀ n, served C hr b ((w.append u).append (laps101 n)) (room101 n x) (i,j)) ∧
      (∀ n m, image C x n = image C x m ↔ sameDepth C n m) ∧
      ∀ (t : List Move) (n r : ℕ),
        let y := room101 (n+8*r) ((run t)^[8] x)
        served C hr b (((w.append u).append (laps101 n)).append (repeatWord t r 8)) y (i,j) ∧
        (residual C y = image C x n ↔ r = 0 ∨ cap C gTwo < 4) := by
  obtain ⟨first,k⟩ := Raw287.named C hc hr b 0
  refine ⟨first,⟨k.1,rfl⟩,fun i j => ?_⟩
  obtain ⟨u,x,h,e⟩ := Raw287.allStarts k.1 i j
  have f : base C hr b _ x (i,j) := ⟨h,e⟩
  exact ⟨u,x,f,reach f,depthIff hc f,eight hc f⟩

end Seeker.Flight290
