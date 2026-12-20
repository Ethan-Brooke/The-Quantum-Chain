/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_the_advancing_address_is_available_after_the_longer_flight_exactly_when_the_complete_history_fits
title: The advancing address is available after the longer flight exactly when the complete history fits
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: The advancing address is available after the longer flight exactly when the complete history fits. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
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

open APFPaper6.TurnRule3 (V3)

theorem actualFront (hc : 1 ≤ C) (h : base C hr b w s a) (n m : ℕ) (lt : n < m) :
    ∃ q : V3, Coupling.height q = elapsed m .first ∧ probeKey .first q ∉ keys ∧
    ¬InClass C gTwo (room101 n s) ⟨gTwo,test .first q⟩ ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,(w.append (laps101 n)).append (test .first q)⟩ ∧
    let p := (w.append (laps101 m)).append (test .first q)
    charge p = insert (probeKey .first q) keys ∧
    (∀ ε, bill86 ε p = 4*ε) ∧
    (InClass C gTwo (launch b) ⟨gTwo,p⟩ ↔ 4 ≤ cap C gTwo) ∧
    ∃ y, Executes step p (launch b) y ∧ satisfies C hr y ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t),
        InClass C gTwo (launch b) ⟨t,p.append u⟩ ↔
        (∃ j, Executes step u y j) ∧
          calibration gTwo (insert (probeKey .first q) keys ∪ charge u) ≤ cap C gTwo := by
  obtain ⟨q,height,yes,no⟩ := frontAnswer hc h n m lt
  refine ⟨q,height,(probePrice q).2.1,no,?_,fullProbe (reach h m) q yes⟩
  intro f
  have k := ((reach h n).1.2.2.2.2.2 (test .first q)).mp f
  exact no ((residualIff C _ ⟨gTwo,test .first q⟩).mp k).1

end Seeker.Flight290
