/-
name: APFSEO_While_two_rings_numbers_of_changes_differ_by_three_at_most_they_settle_as_far_apart_as_they_started_and_with_no_such_bound_one_end_is_reached_from_every_pair_of_starts
title: While two rings numbers of changes differ by three at most they settle as far apart as they started, and with no such bound one end is reached from every pair of starts
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. shifted, memory, arrives_with, offset_back, inherited: what is kept.
 2. no_inference, blind: what cannot be told from the end; and a reading that is blind to a common turn says the same of every pair alike.
note: The guard on the contact and when it is tried are supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_HowManyQuarterTurnsOneRingIsAheadOfTheOther
import Theorems.Thm_APFSEO_Two_rings_that_started_alike_settle_alike_exactly_when_their_numbers_of_changes_agree_in_sixteens_and_the_end_alone_does_not_tell_the_start_but_the_end_with_the_number_does
import Definitions.Def_APFSEO_TheCommonEndOfTwoRingsByTheirCommonStart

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

theorem shifted {a b y z : St} {l : List Click} (ha : held a) (hb : held b)
    (v : valid (fire (a,b)) l = true) (e : run (fire (a,b)) l = (y,z))
    (hy : held y) (hz : held z) {p : ℕ} (initial : offset p a b) (q : ℕ) :
    offset q y z ↔ (q + countA l / 4) % 4 = (p + countB l / 4) % 4 := by
  obtain ⟨_,_,r,s⟩ := SerialContact.clock_reading ha hb v e hy hz
  unfold offset at *
  rw [r,s,← initial,← Function.iterate_add_apply,← Function.iterate_add_apply,
    Nat.add_comm (countB l / 4) p,exactly_mod a ha]

theorem memory {a b y z : St} {l : List Click} (ha : held a) (hb : held b)
    (v : valid (fire (a,b)) l = true) (e : run (fire (a,b)) l = (y,z))
    (hy : held y) (hz : held z) {p : ℕ} (initial : offset p a b) :
    offset p y z ↔ countA l % 16 = countB l % 16 := by
  obtain ⟨m,n,_,_⟩ := SerialContact.clock_reading ha hb v e hy hz
  rw [shifted ha hb v e hy hz initial]
  omega

theorem arrives_with {a b : St} (ha : held a) (hb : held b) : ∃ p : Fin 4, offset p.val a b := by
  unfold offset
  rcases four _ ha with rfl|rfl|rfl|rfl <;>
    rcases four _ hb with rfl|rfl|rfl|rfl <;> decide +kernel

theorem offset_back {a b y z : St} {l : List Click} (ha : held a) (hb : held b)
    (v : valid (fire (a,b)) l = true) (e : run (fire (a,b)) l = (y,z))
    (hy : held y) (hz : held z) (small : closeBy 3 l) (q : ℕ) :
    offset q y z ↔ offset q a b := by
  obtain ⟨p,t⟩ := arrives_with ha hb
  obtain ⟨m,n,_,_⟩ := SerialContact.clock_reading ha hb v e hy hz
  unfold closeBy at small
  have h : countA l = countB l := by omega
  rw [shifted ha hb v e hy hz t,h]
  unfold offset at t ⊢
  rw [← t,exactly_mod a ha]
  omega

/-- The experiment preserves pre-existing agreement in this regime,
    and cannot produce agreement from unequal starting phases. -/
theorem inherited {a b y z : St} {l : List Click} (ha : held a) (hb : held b)
    (v : valid (fire (a,b)) l = true) (e : run (fire (a,b)) l = (y,z))
    (hy : held y) (hz : held z) (small : closeBy 3 l) :
    y = z ↔ a = b := offset_back ha hb v e hy hz small 0

/-- When the count restriction is dropped, the same ending can be
    obtained from every pair of starting phases with prompt contact. -/
theorem no_inference (a b : St) (ha : held a) (hb : held b) :
    path (fire (a,b)) (z3,z3) 0 :=
  (SerialContact.twelve _ _ _ _ ha hb (by decide) (by decide)).mpr (by decide)

theorem blind {X : Type*} (F : Rings → X)
    (h : ∀ a b, held a → held b → F (knock a,knock b) = F (a,b))
    (a b : St) (ha : held a) (hb : held b) : F (a,a) = F (b,b) := by
  obtain ⟨p,t⟩ := arrives_with ha hb
  have f : ∀ n : ℕ, F (a,a) = F (knock^[n] a,knock^[n] a) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      have q := (all_counts a ha k).2
      rw [Function.iterate_succ_apply',h _ _ q q]
      exact ih
  unfold offset at t
  rw [← t]
  exact f p.val

end SharedOrigin
