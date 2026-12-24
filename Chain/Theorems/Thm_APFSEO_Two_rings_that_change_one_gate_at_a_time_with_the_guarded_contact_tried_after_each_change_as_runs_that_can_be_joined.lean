/-
name: APFSEO_Two_rings_that_change_one_gate_at_a_time_with_the_guarded_contact_tried_after_each_change_as_runs_that_can_be_joined
title: Two rings that change one gate at a time with the guarded contact tried after each change, as runs that can be joined
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 append_moves, join, gate_change, step_local: every step is a change of one open gate.
note: The guard on the contact and when it is tried are supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_OneGateChangeAtATimeOnTwoRingsWithTheContactAfterIt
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

theorem append_moves (u : Rings) (l r : List Click) :
    valid u (l ++ r) = (valid u l && valid (run u l) r) ∧
    misses (l ++ r) = misses l + misses r := by
  induction l generalizing u with
  | nil => simp [run,misses,valid]
  | cons c l ih =>
    obtain ⟨a,b⟩ := ih (advance u c)
    simp [valid,a,run,misses,b,Bool.and_assoc,Nat.add_assoc]

theorem join {u v w : Rings} {j k : ℕ} (a : path u v j) (b : path v w k) :
    path u w (j+k) := by
  obtain ⟨l,p,h,rfl⟩ := a
  obtain ⟨r,t,f,rfl⟩ := b
  obtain ⟨g,m⟩ := append_moves u l r
  exact ⟨l ++ r,by rw [g,p,t]; rfl,by rw [m,h,f],by simp [run]⟩

theorem gate_change (a : St) (i : Fin 8) (e : eightStep a.1 a.2 i ≠ a.2 i) :
    TurnsSome a.1 a.2 (changeOne a i).2 := by
  constructor
  · intro q
    exact e (by simpa [changeOne] using congrFun q i)
  · intro j
    by_cases h : j = i
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)

theorem step_local {u : Rings} {c : Click} (e : moves u c = true) :
    (c.1 = 0 ∧ TurnsSome u.1.1 u.1.2 (changeOne u.1 c.2.1).2) ∨
    (c.1 ≠ 0 ∧ TurnsSome u.2.1 u.2.2 (changeOne u.2 c.2.1).2) := by
  by_cases h : c.1 = 0
  · exact Or.inl ⟨h,gate_change _ _ (by simpa [moves,h] using e)⟩
  · exact Or.inr ⟨h,gate_change _ _ (by simpa [moves,h] using e)⟩

end SerialContact
