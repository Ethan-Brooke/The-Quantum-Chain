/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_the_same_reached_arrays_cancel_in_opposite_ports_under_the_two_candidate_readings
title: The two candidate readings erase opposite ports of the same retained data after both native reads
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: The two candidate readings erase opposite ports of the same retained data after both native reads. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_sum_and_difference_of_a_sign_pair_and_its_double_turn_have_opposite_nonzero_minors
import Theorems.Thm_APFSeeker_the_same_serial_read_of_both_outputs_is_admitted_exactly_for_a_relative_turn

set_option autoImplicit false

namespace Seeker.Meet317

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

theorem retain (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    let A := joint s.2
    port (last s) false = A + twice A ∧
    port (last s) true = A - twice A ∧
    minor (port (last s) false) = 4 ∧ minor (port (last s) true) = -4 := by
  intro A
  have keep (d : Bool) : port (last s) d = port (marked false true s) d :=
    ((readPreserves _ true d).2.2).trans (readPreserves _ false d).2.2
  obtain ⟨u,v⟩ := outputs false true s h
  rw [keep,keep,u,v]
  exact ⟨rfl,rfl,minors s⟩

theorem views (s : Room) (h : ∀ j, held (context89 s.2 j)) :
    let A := joint s.2
    let P := port (last s) false
    let D := port (last s) true
    productReading P = 0 ∧ conjReading P = conjReading A + conjReading A ∧
    productReading D = productReading A + productReading A ∧ conjReading D = 0 := by
  intro A P D
  obtain ⟨l,r,_⟩ := retain s h
  change productReading (port (last s) false) = 0 ∧
    conjReading (port (last s) false) = conjReading A + conjReading A ∧
    productReading (port (last s) true) = productReading A + productReading A ∧
    conjReading (port (last s) true) = 0
  rw [l,r]
  unfold A
  refine ⟨?_,?_,?_,?_⟩ <;> ext <;>
    simp [productReading,conjReading,twice,knockFirst,knockSecond] <;> ring

/-- Only the minimal implication from a successful positive test to a nonzero
candidate signal is used. The common trial invalidates it for both choices. -/
theorem notExclusive {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) :
    let u := viewed w false true
    let A := marked false true s
    ¬ (InClass C gTwo x ⟨gTwo,u.append (read false)⟩ →
      productReading (port A false) ≠ 0) ∧
    ¬ (InClass C gTwo x ⟨gTwo,(u.append (read false)).append (read true)⟩ →
      conjReading (port A true) ≠ 0) := by
  intro u A
  obtain ⟨f,g,_⟩ := serial p false true
  obtain ⟨a,_,_,b⟩ := views s p.2.2.1.2.2
  have k (d : Bool) : port (last s) d = port A d :=
    ((readPreserves _ true d).2.2).trans (readPreserves _ false d).2.2
  rw [k] at a b
  exact ⟨fun h => h f.2.1 a,fun h => h (g.mpr (by decide)) b⟩

end Seeker.Meet317
