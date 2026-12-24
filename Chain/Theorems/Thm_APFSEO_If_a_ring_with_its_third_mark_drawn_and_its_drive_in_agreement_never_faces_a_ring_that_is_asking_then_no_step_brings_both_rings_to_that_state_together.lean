/-
name: APFSEO_If_a_ring_with_its_third_mark_drawn_and_its_drive_in_agreement_never_faces_a_ring_that_is_asking_then_no_step_brings_both_rings_to_that_state_together
title: If a ring with its third mark drawn and its drive in agreement never faces a ring that is asking, then no step brings both rings to that state together
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. at_rest, quiet_gate, no_invention: one ring.
 2. after_contact, one_side: the contact, and any gates of one ring.
note: The guard on the contact and when it is tried are supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARingThatIsHighAndTwoRingsThatAreClearOfEachOther
import Theorems.Thm_APFSEO_On_the_histories_of_safe_crossings_five_bits_tell_whether_a_ring_is_ready_but_if_any_one_bit_may_be_wrong_all_nine_are_needed
import Definitions.Def_APFSEO_StatesReachedSafelyAndStatesOneBitAwayFromAFirstTurn

set_option autoImplicit false

namespace SerialContact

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

theorem at_rest (a : St) (ha : held a) : pendingBit a = false := by
  rcases four a ha with rfl|rfl|rfl|rfl <;> decide

theorem quiet_gate {a : St} (ha : reached a) (q : pendingBit a = false) :
    (a.2 3 = true → enabled a = true) ∧ eightStep a.1 a.2 3 = a.2 3 := by
  obtain ⟨u,n,m⟩ := ha
  obtain ⟨p,t⟩ := (histories _ _ _).mp m
  have r := forecast t
  clear m t
  generalize knock^[n] u = z at r
  revert q
  cases r with
  | rest h => rcases four _ h with rfl|rfl|rfl|rfl <;> decide
  | @normal u k h hk =>
    rcases four u h with rfl|rfl|rfl|rfl <;> interval_cases k <;> decide
  | pendingStep b i e _ =>
    rcases e with rfl|rfl|rfl|rfl <;> cases b <;> decide

theorem no_invention {a b : St} (ha : reached a) (_hb : reached b)
    (e : high (relay (allow b a) a)) : high a ∧ pendingBit b = false := by
  cases h : allow b a with
  | true =>
    have q := (ContactStudy.exact_allow ha.choose_spec.choose_spec).mp h
    have r := ContactStudy.quiet_sender a ((ContactStudy.criterion ha.choose_spec.choose_spec).mp q.2)
    rw [h] at e
    have g : pendingBit (trigger a) = false := e.1
    rw [ContactStudy.change_flag,r] at g
    contradiction
  | false =>
    rw [h] at e
    have u : high a := e
    have w := (ContactStudy.criterion ha.choose_spec.choose_spec).mpr ((quiet_gate ha u.1).1 u.2)
    refine ⟨u,?_⟩
    by_contra d
    have yes := (ContactStudy.exact_allow ha.choose_spec.choose_spec (a := b)).mpr
      ⟨Bool.eq_true_of_not_eq_false d,w⟩
    simp [h] at yes

theorem after_contact {a b : St} (ha : reached a) (hb : reached b) :
    localPair (checkedRoute (a,b)) ∧ clearPair (checkedRoute (a,b)) ∧
      (exclusive (a,b) → exclusive (checkedRoute (a,b))) := by
  have m := ha.choose_spec.choose_spec
  have n := hb.choose_spec.choose_spec
  refine ⟨⟨⟨_,_,(ContactStudy.update n m).1⟩,⟨_,_,(ContactStudy.update m n).1⟩⟩,⟨?_,?_⟩,?_⟩
  · intro h
    obtain ⟨d,r⟩ := no_invention ha hb h
    change pendingBit (relay (allow a b) b) = false
    simp [allow,relay,d.1,r]
  · intro h
    obtain ⟨d,r⟩ := no_invention hb ha h
    change pendingBit (relay (allow b a) a) = false
    simp [allow,relay,d.1,r]
  · intro h w
    exact h ⟨(no_invention ha hb w.1).1,(no_invention hb ha w.2).1⟩

/-- Update any subset of gates on one side. A contact can be postponed
    except where a high side faces a pending opposite request. -/
theorem one_side {a b : St} {v : Fin 8 → Bool} (ha : reached a)
    (c : high b → pendingBit a = false) (e : exclusive (a,b))
    (t : TurnsSome a.1 a.2 v) : exclusive ((a.1,v),b) := by
  rintro ⟨h,d⟩
  have q := c d
  have eq : v 3 = a.2 3 := by
    rcases t.2 3 with j|j
    · exact j
    · exact j.trans (quiet_gate ha q).2
  exact e ⟨⟨q,eq.symm.trans h.2⟩,d⟩

end SerialContact
