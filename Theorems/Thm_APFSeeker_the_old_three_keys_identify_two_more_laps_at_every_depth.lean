/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_the_old_three_keys_identify_two_more_laps_at_every_depth
title: Two more free laps restore all spent-prefix answers below capacity four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: Two more free laps restore all spent-prefix answers below capacity four. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_reached_marks_can_be_kept_in_the_depth_comparison_without_a_second_physical_launch
import Theorems.Thm_APFSeeker_every_three_key_test_agrees_on_the_named_trial_at_all_flight_lengths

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

theorem route (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (e : Executes step sameWord.val.2 x y) (r : Route) :
    remaining C x (prefixWord false r) = image C y (depth false r) := by
  funext u
  exact propext ((routeFuture C hc hr e false r u).trans (residualIff C _ u).symm)

theorem two (hc : 1 ≤ C) (h : base C hr b w s a) :
    image C s 0 = image C s 2 ↔ cap C gTwo < 4 := by
  obtain ⟨_,_,ad,e,met,_⟩ := Service118.named118 C hc hr b false s.2
  have k := Service118.allBoundary C hc hr e ad met false
  rw [route C hc hr e,route C hc hr e] at k
  rw [refImage h 0,refImage h 2]
  exact k

theorem twoMore (hc : 1 ≤ C) (h : base C hr b w s a) (small : cap C gTwo < 4) (n : ℕ) :
    image C s n = image C s (n+2) := by
  have d := later ((two hc h).mpr small) n
  rw [Nat.zero_add,Nat.add_comm 2] at d
  exact d

theorem reduce (hc : 1 ≤ C) (h : base C hr b w s a) (small : cap C gTwo < 4) (n : ℕ) :
    image C s n = image C s (n%2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases f : n < 2
    · rw [Nat.mod_eq_of_lt f]
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+2 := ⟨n-2,by omega⟩
    rw [← twoMore hc h small k,show (k+2)%2 = k%2 by omega]
    exact ih k (by omega)

theorem depthSuffices (hc : 1 ≤ C) (h : base C hr b w s a) (n m : ℕ)
    (e : sameDepth C n m) : image C s n = image C s m := by
  rcases e with rfl | ⟨f,u⟩
  · rfl
  rw [reduce hc h f n,reduce hc h f m,u]

end Seeker.Flight290
