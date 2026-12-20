/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_every_shared_flight_preserves_and_reflects_the_entire_paid_comparison
title: Every shared flight preserves and reflects the entire paid comparison
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: Every shared flight preserves and reflects the entire paid comparison. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_spent_prefix_distinguishes_parity_or_exact_depth_according_to_capacity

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

theorem completeIff (hc : 1 ≤ C) (h : base C hr b w s a) (k : base C hr b v z d) (n m : ℕ) :
    image C s n = image C z m ↔ a = d ∧ sameDepth C n m := by
  constructor
  · intro e
    have f := Frame194.recover (reach h n) (reach k m) e
    subst d
    exact ⟨rfl,(depthIff hc h n m).mp (e.trans (sameMarks h k m).symm)⟩
  · rintro ⟨rfl,j⟩
    exact (depthSuffices hc h n m j).trans (sameMarks h k m)

theorem shift (C : NNReal) (n m r : ℕ) :
    sameDepth C (n+r) (m+r) ↔ sameDepth C n m := by
  unfold sameDepth
  by_cases f : cap C gTwo < 4
  · simp only [f,true_and]
    omega
  · simp [f]

theorem reflect (hc : 1 ≤ C) (h : base C hr b w s a) (k : base C hr b v z d) (n m r : ℕ) :
    image C s (n+r) = image C z (m+r) ↔ image C s n = image C z m := by
  rw [completeIff hc h k,completeIff hc h k,shift]

theorem returnIff (hc : 1 ≤ C) (h : base C hr b w s a) (n r : ℕ) (p : 0 < r) :
    image C s (n+r) = image C s n ↔ cap C gTwo < 4 ∧ r % 2 = 0 := by
  rw [depthIff hc h]
  unfold sameDepth
  rw [or_iff_right (show n+r ≠ n by omega)]
  exact and_congr_right fun _ => by omega

theorem pairReturn (hc : 1 ≤ C) (h : base C hr b w s a) (n : ℕ) :
    served C hr b (w.append (laps101 (n+1))) (room101 (n+1) s) a ∧
    served C hr b (w.append (laps101 (n+2))) (room101 (n+2) s) a ∧
    image C s (n+1) ≠ image C s n ∧
    (image C s (n+2) = image C s n ↔ cap C gTwo < 4) ∧
    InClass C gTwo (room101 n s) ≠ InClass C gTwo (room101 (n+2) s) := by
  refine ⟨reach h _,reach h _,?_,?_,classDifferent hc h _ _ (by omega)⟩
  · intro e
    exact absurd ((returnIff hc h n 1 (by decide)).mp e).2 (by decide)
  · rw [returnIff hc h n 2 (by decide),and_iff_left (by decide)]

end Seeker.Flight290
