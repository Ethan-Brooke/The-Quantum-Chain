/-
name: APFSEO_Two_rings_that_started_alike_settle_alike_exactly_when_their_numbers_of_changes_agree_in_sixteens_and_the_end_alone_does_not_tell_the_start_but_the_end_with_the_number_does
title: Two rings that started alike settle alike exactly when their numbers of changes agree in sixteens, and the end alone does not tell the start, but the end with the number does
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. orbit_four, reduce_turns, exactly_mod, reunion, small_gap: any order, any contacts missed.
 2. recover_origin, mapping, loss_and_recovery: three starts come to one end.
note: The guard on the contact and when it is tried are supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheCommonEndOfTwoRingsByTheirCommonStart
import Theorems.Thm_APFSEO_Two_rings_that_start_alike_and_keep_to_one_change_of_each_other_always_settle_and_always_alike_after_a_number_of_changes_fixed_by_the_start
import Definitions.Def_APFSEO_ARunThatKeepsToOneChangeAndFinishes

set_option autoImplicit false

namespace SharedOrigin

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open ContactStudy (Rings pendingBit allow checkedRoute trigger relay receptive reached)

open SerialContact (Click fire run valid advance moves misses path countA countB jointRest)

open ContactStudy (rings)

theorem orbit_four (a : St) (ha : held a) : knock^[4] a = a := by
  rcases four _ ha with rfl|rfl|rfl|rfl <;> decide

theorem reduce_turns (a : St) (ha : held a) (n : ℕ) :
    knock^[n] a = knock^[n%4] a := by
  have p (j : ℕ) : knock^[4*j] a = a := by
    induction j with
    | zero => rfl
    | succ i ih =>
      rw [Nat.mul_succ,Function.iterate_add_apply,orbit_four _ ha,ih]
  calc
    knock^[n] a = knock^[n%4+4*(n/4)] a := by rw [Nat.mod_add_div]
    _ = _ := by rw [Function.iterate_add_apply,p]

theorem exactly_mod (a : St) (ha : held a) (i j : ℕ) :
    knock^[i] a = knock^[j] a ↔ i%4 = j%4 := by
  have injective : ∀ p q : Fin 4, knock^[p.val] a = knock^[q.val] a → p.val = q.val := by
    rcases four _ ha with rfl|rfl|rfl|rfl <;> decide +kernel
  rw [reduce_turns _ ha i,reduce_turns _ ha j]
  exact ⟨injective ⟨i%4,by omega⟩ ⟨j%4,by omega⟩,fun e => by rw [e]⟩

/-- One common starting phase. No bound on skew or contact omissions.
    Equality at a settled return sees only the difference modulo 16. -/
theorem reunion {a y z : St} {l : List Click} (ha : held a)
    (v : valid (fire (a,a)) l = true) (e : run (fire (a,a)) l = (y,z))
    (hy : held y) (hz : held z) :
    y = z ↔ countA l % 16 = countB l % 16 := by
  obtain ⟨m,n,r,s⟩ := SerialContact.clock_reading ha ha v e hy hz
  rw [r,s,exactly_mod a ha]
  omega

theorem small_gap {a y z : St} {l : List Click} (ha : held a)
    (v : valid (fire (a,a)) l = true) (e : run (fire (a,a)) l = (y,z))
    (hy : held y) (hz : held z) (q : closeBy 3 l) : y = z ∧ countA l = countB l := by
  obtain ⟨m,n,_,_⟩ := SerialContact.clock_reading ha ha v e hy hz
  unfold closeBy at q
  have h : countA l = countB l := by omega
  exact ⟨(reunion ha v e hy hz).mpr (by rw [h]),h⟩

/-- A common phase can be reconstructed from one bank's held return
    and the number of actual changes on that bank. Counting is external. -/
theorem recover_origin {a y z : St} {l : List Click} (ha : held a)
    (v : valid (fire (a,a)) l = true) (e : run (fire (a,a)) l = (y,z))
    (hy : held y) (hz : held z) : knock^[4 - (countA l / 4) % 4] y = a := by
  obtain ⟨_,_,r,_⟩ := SerialContact.clock_reading ha ha v e hy hz
  rw [r,reduce_turns a ha (countA l / 4),← Function.iterate_add_apply,
    show 4 - (countA l / 4) % 4 + (countA l / 4) % 4 = 4 by omega,orbit_four a ha]

theorem mapping :
    (result z0,roundsLeft z0) = (z3,12) ∧ (result z1,roundsLeft z1) = (z3,8) ∧
    (result z2,roundsLeft z2) = (z3,4) ∧ (result z3,roundsLeft z3) = (z0,4) := by decide

theorem loss_and_recovery :
    (¬ ∃ f : St → St, ∀ a, held a → f (result a) = a) ∧
    (∀ a b, held a → held b → result a = result b → roundsLeft a = roundsLeft b → a = b) ∧
    result (knock z0) ≠ knock (result z0) := by
  refine ⟨?_,?_,by decide⟩
  · rintro ⟨f,g⟩
    have p := g z0 (by decide)
    have q := g z1 (by decide)
    exact (by decide : z0 ≠ z1) (p.symm.trans q)
  · intro a b ha hb
    rcases four _ ha with rfl|rfl|rfl|rfl <;> rcases four _ hb with rfl|rfl|rfl|rfl <;> decide

end SharedOrigin
