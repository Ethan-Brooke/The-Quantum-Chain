/-
name: APFVoid_Three_tests_of_doubling_on_one_pair_hold_only_while_the_reference_has_room_so_a_run_of_two_rounds_or_more_fails_one_of_them_at_its_own_length
title: Three tests of doubling on one pair hold only while the reference has room, so a run of two rounds or more fails one of them at its own length
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 pair, test, original, split, fromMerge, threeOnly, atMost.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoEqualPartsRunOnOnePairAndSetAgainstTheirDoubleAChangeThatKeepsTheLengthAndOneReadAfterThePartsHaveMerged
import Theorems.Thm_APFVoid_Two_words_of_visits_read_alike_in_every_test_of_four_records_exactly_when_they_have_the_same_number_of_visits_and_the_same_signed_excess_and_every_excess_up_to_it_is_had
import Definitions.Def_APFVoid_TwoWordsAlikeInCompletedTestsAWordOfForwardAndVacantVisitsOfAGivenLengthAndTheWordTurnedOver

set_option autoImplicit false

noncomputable section

namespace Astra.Compare046

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

theorem pair (p q : Tape) : blank (done (p++q)) ↔ val p + val q=0 := by
  rw [Balance046.zero,together]

theorem test (F : Tape → Tape) (m k : ℕ) :
    blank (done (twice F m k)) ↔ val (F (stretch m (2*k)))=2*val (F (stretch m k)) := by
  rw [twice,Balance046.zero,together,together,(opposite _).2]; omega

theorem original (m k : ℕ) : blank (done (twice id m k)) := by
  rw [test]; simp only [id_eq,value]; omega

theorem split (m k : ℕ) (hk : 2*k≤m) :
    same (stretch m k++stretch m k) (stretch m (2*k)++stretch m 0) := by
  rw [exactSame,List.length_append,List.length_append,Balance046.length (show k≤m by omega),
    Balance046.length hk,Balance046.length (Nat.zero_le m),together,together,value,value,value]
  omega

theorem fromMerge {F m} (h : afterMerge m F) (z : blank (done (F (stretch m 0))))
    {k : ℕ} (hk : 2*k≤m) : blank (done (twice F m k)) := by
  have a := Balance046.length (show k≤m by omega)
  have j : same (F (stretch m k) ++ F (stretch m k)) (F (stretch m (2*k)) ++ F (stretch m 0)) :=
    h _ _ _ _ a a (Balance046.length hk) (Balance046.length (Nat.zero_le m)) (split m k hk)
  have eq := ((exactSame _ _).mp j).2
  rw [together,together] at eq
  rw [Balance046.zero] at z
  rw [test]; omega

theorem threeOnly {m : ℕ} (w : 8≤m) {F : Tape → Tape} (h : checks m F) :
    val (F (stretch m 8))=8*val (F (stretch m 1)) := by
  have x := (test F m 1).mp (h 1 (.inl rfl) (by omega))
  have y := (test F m 2).mp (h 2 (.inr (.inl rfl)) (by omega))
  have z := (test F m 4).mp (h 4 (.inr (.inr rfl)) (by omega))
  norm_num at x y z
  omega

theorem atMost {n : ℕ} {F : Tape → Tape} (h : checks (4*n) F)
    (v : val (F (stretch (4*n) 1))=n)
    (r : 8≤4*n → (F (stretch (4*n) 8)).length ≤ 4*n) : n≤1 := by
  by_contra k
  have w : 8≤4*n := by omega
  have z := threeOnly w h
  rw [v] at z
  have b := (Balance046.bound (F (stretch (4*n) 8))).2
  have := r w
  omega

end Astra.Compare046
