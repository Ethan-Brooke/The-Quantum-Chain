/-
name: APFSEO_If_neither_of_two_rings_may_be_more_than_one_gate_change_ahead_of_the_other_then_the_changes_come_in_pairs_one_on_each_ring
title: If neither of two rings may be more than one gate change ahead of the other, then the changes come in pairs, one on each ring
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 lead_nil, lead_pair, no_contact_gap, legal_pair, terminal, count_append, lead_by_blocks: runs cut into pairs.
note: The guard on the contact and when it is tried are supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_HowFarOneRingMayBeAheadOfTheOther
import Theorems.Thm_APFSEO_The_same_eight_gate_changes_on_two_rings_either_settle_both_or_leave_both_running_for_as_long_as_one_likes_by_whether_one_contact_was_missed_with_all_sixteen_gates_alike
import Definitions.Def_APFSEO_BothRingsSettledAndTheEightChangesWithOneContactMissedOrNot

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

theorem lead_nil (w : ℕ) : lead w [] := by
  intro i
  simp [closeBy,countA,countB]

theorem lead_pair (c d : Click) (l : List Click) :
    lead 1 (c :: d :: l) ↔ c.1 ≠ d.1 ∧ lead 1 l := by
  have shift (e : c.1 ≠ d.1) (k : ℕ) :
      closeBy 1 ((c :: d :: l).take (k+2)) ↔ closeBy 1 (l.take k) := by
    simp only [closeBy,List.take_succ_cons,countA,countB]
    split <;> split <;> omega
  constructor
  · intro h
    have q := h 2
    have e : c.1 ≠ d.1 := by
      intro t
      simp only [closeBy,List.take_succ_cons,List.take_zero,countA,countB,t] at q
      split at q <;> omega
    exact ⟨e,fun k => (shift e k).mp (h _)⟩
  · rintro ⟨e,h⟩ k
    rcases k with _|(_|k)
    · simp [closeBy,countA,countB]
    · simp only [closeBy,List.take_succ_cons,List.take_zero,countA,countB]
      split <;> omega
    · exact (shift e k).mpr (h k)

theorem no_contact_gap {c : Click} {l : List Click} (h : misses (c::l) = 0) :
    c.2.2 = false ∧ misses l = 0 := by
  cases e : c.2.2 <;> simp [misses,e] at h ⊢
  exact h

theorem legal_pair (u : Rings) (c d : Click) (l : List Click) :
    legal u (c::d::l) ↔ c.2.2 = false ∧ d.2.2 = false ∧ c.1 ≠ d.1 ∧
      moves u c = true ∧ moves (advance u c) d = true ∧
      legal (advance (advance u c) d) l := by
  constructor
  · rintro ⟨v,r,p⟩
    obtain ⟨a,g⟩ := no_contact_gap r
    obtain ⟨b,t⟩ := no_contact_gap g
    obtain ⟨s,h⟩ := (lead_pair _ _ _).mp p
    obtain ⟨x,y⟩ := (Bool.and_eq_true _ _).mp v
    obtain ⟨j,k⟩ := (Bool.and_eq_true _ _).mp y
    exact ⟨a,b,s,x,j,k,t,h⟩
  · rintro ⟨a,b,s,x,j,k,t,h⟩
    exact ⟨by simp [valid,x,j,k],by simp [misses,a,b,t],(lead_pair _ _ _).mpr ⟨s,h⟩⟩

theorem terminal {u : Rings} {l r : List Click} (v : valid u (l ++ r) = true)
    (e : jointRest (run u l)) : r = [] := by
  rw [(SerialContact.append_moves _ _ _).1] at v
  cases r with
  | nil => rfl
  | cons c r =>
    have h := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp v).2).1
    rw [SerialContact.blocked e c] at h
    contradiction

theorem count_append (l r : List Click) :
    countA (l ++ r) = countA l + countA r ∧ countB (l ++ r) = countB l + countB r := by
  induction l with
  | nil => simp [countA,countB]
  | cons a l ih => simp [countA,countB,ih.1,ih.2,Nat.add_assoc]

theorem lead_by_blocks {w : ℕ} {l r : List Click} (a : lead w l) (b : lead w r)
    (q : countA l = countB l) : lead w (l ++ r) := by
  intro k
  rw [List.take_append]
  by_cases e : k ≤ l.length
  · rw [Nat.sub_eq_zero_of_le e,List.take_zero,List.append_nil]
    exact a _
  · rw [List.take_of_length_le (by omega)]
    have h := b (k-l.length)
    obtain ⟨j,m⟩ := count_append l (r.take (k-l.length))
    unfold closeBy at *
    rw [j,m]
    omega

end SharedOrigin
