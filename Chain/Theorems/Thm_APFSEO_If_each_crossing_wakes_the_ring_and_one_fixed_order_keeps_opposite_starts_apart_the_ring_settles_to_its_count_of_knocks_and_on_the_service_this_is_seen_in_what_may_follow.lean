/-
name: APFSEO_If_each_crossing_wakes_the_ring_and_one_fixed_order_keeps_opposite_starts_apart_the_ring_settles_to_its_count_of_knocks_and_on_the_service_this_is_seen_in_what_may_follow
title: If each crossing wakes the ring and one fixed order keeps opposite starts apart, the ring settles to its count of knocks, and on the service this is seen in what may follow
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When do two update orders count as the same turn?" (Closet apf-seo/time-one-step-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. from_one_order, counted: the histories are the same as before.
 2. one_action: the two orders, and one hold.
 3. across, exchange_test: one order on two starts, against two orders on one.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_HistoriesInWhichOneFixedOrderKeepsOppositeStartsApartAtEachCrossing
import Theorems.Thm_APFSEO_On_a_history_of_safe_crossings_either_order_keeps_two_opposite_starts_apart_exactly_when_the_next_crossing_is_allowed_and_the_paid_service_can_make_such_a_history
import Theorems.Thm_APFSEO_One_hold_of_the_outputs_gives_what_one_fixed_order_does_to_two_opposite_starts_exactly_when_the_crossing_is_allowed_and_then_it_is_the_second_rings_quarter_turn
import Definitions.Def_APFSEO_OneHoldThatGivesTheResultOnAStartAndOnItsOpposite

set_option autoImplicit false

namespace OneStep

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation APFOne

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

theorem from_one_order (u z : St) (n : ℕ) : Kept u n z ↔ Motion u n z := by
  constructor
  · intro e
    induction e with
    | start h => exact Motion.start h
    | gate _ m ih => exact Motion.gate ih m
    | cross _ a f ih => exact Motion.cross ih ((responds ih a _).mp f)
  · intro e
    induction e with
    | start h => exact Kept.start h
    | gate _ m ih => exact Kept.gate ih m
    | cross m d ih => exact Kept.cross ih d.1 ((responds m d.1 false).mpr d)

theorem counted {u z : St} {n : ℕ} (h : Kept u n z) :
    (held z ∨ Settles z) ∧ (∃ v, EndsAt z v) ∧
    ∀ v, EndsAt z v → (z.1,v) = knock^[n] u :=
  count_turns ((from_one_order _ _ _).mp h)

theorem one_action (p : Active C hr x w s) (h0 : held (bank s.2 0))
    {u : St} {n : ℕ} (m : Motion u n (bank s.2 1)) (a : uptake (bank s.2 1)) (b : Bool) :
    let f := sameFutures C x (branch w false) (branch w true)
    let r := bank s.2 0
    let z := bank s.2 1
    let q := knock^[n] u
    (f ↔ ∃ g : Hold 2, realizes r q z b g) ∧
    (f ↔ faithful b z) ∧
    (f → ∀ i, realizes r q z i RingExperiment.turn) ∧
    (¬f → ∀ i, returnedBy i z = Blank362.target (!z.1) i ∧
      returnedBy i (twin z) = returnedBy i z ∧ ¬ ∃ g : Hold 2, realizes r q z i g) := by
  have h := forecast_ready m a
  have d := Blank362.joint_test p h0 m a
  have e := d.1.symm.trans d.2.2.1
  refine ⟨e.trans (hold_iff m h a _ b).symm,e.trans (responds m a b).symm,?_,?_⟩
  · exact fun f i => standard m h (e.mp f) _ i
  · intro v i
    have no := mt e.mpr v
    have bad : ¬faithful i (bank s.2 1) := mt (responds m a i).mp no
    exact ⟨chooses h a no i,(not_ne_iff.mp bad).symm,mt (hold_iff m h a _ i).mp no⟩

variable {t : Room} {v : Local}

/-- A fixed order, two opposite preparations. The complete paid prefix is
    retained in each comparison. The reference and grid match. -/
theorem across (p : Active C hr x w s) (q : Active C hr x v t)
    (g : s.1 = t.1) (h0 : held (bank s.2 0)) (r : bank t.2 0 = bank s.2 0)
    (d : bank t.2 1 = twin (bank s.2 1))
    {u : St} {n : ℕ} (m : Motion u n (bank s.2 1)) (a : uptake (bank s.2 1))
    (b : Bool) :
    sameFutures C x (branch w b) (branch v b) ↔ ¬faithful b (bank s.2 1) := by
  have h := forecast_ready m a
  have k : Follow true (bank t.2 1) (knock^[n] (twin u)) := by
    rw [d]
    exact forecast_ready (reflected_motion m) (flip_uptake a)
  have r0 : held (bank t.2 0) := r.symm ▸ h0
  obtain ⟨_,_,ps,ls,es,_,_⟩ := available p h0 h b
  obtain ⟨_,_,pt,lt,et,_,_⟩ := available q r0 k b
  have drive : (bank (actW s (offered b)).2 1).1 = (bank (actW t (offered b)).2 1).1 := by
    rw [es,et,d]; rfl
  rw [d] at et
  constructor
  · intro eq
    have test := (Blank362.reading ps).1.symm.trans
      ((eq Blank362.screen).trans (Blank362.reading pt).1)
    have bits : ∀ i j : Bool, (i = true ↔ j = true) → i = j := by decide
    have y := Blank362.determine (a := bank (actW s (offered b)).2 1)
      (b := bank (actW t (offered b)).2 1) (ps.2.2.1.2.2 1) (pt.2.2.1.2.2 1)
      drive (bits _ _ test)
    exact fun f => f (es.symm.trans (y.trans et))
  · intro e
    have m0 : returnedBy b (bank s.2 1) = returnedBy b (twin (bank s.2 1)) := not_ne_iff.mp e
    apply Blank362.transfer ps pt
    apply Blank362.bank_agreement ps pt
    · exact (Blank362.grid s _).trans (g.trans (Blank362.grid t _).symm)
    · exact ls.trans (lt.trans r).symm
    · exact es.trans (m0.trans et.symm)

/-- Same start, two orders agree exactly when the same order on opposite
    starts leaves an operational difference. -/
theorem exchange_test (p : Active C hr x w s) (q : Active C hr x v t)
    (g : s.1 = t.1) (h0 : held (bank s.2 0)) (r : bank t.2 0 = bank s.2 0)
    (d : bank t.2 1 = twin (bank s.2 1))
    {u : St} {n : ℕ} (m : Motion u n (bank s.2 1)) (a : uptake (bank s.2 1))
    (b : Bool) :
    sameFutures C x (branch w false) (branch w true) ↔
      ¬ sameFutures C x (branch w b) (branch v b) := by
  rw [across p q g h0 r d m a b,not_not]
  exact (one_action p h0 m a b).2.1

end OneStep
