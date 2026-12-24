/-
name: APFVoid_At_eight_visits_a_relabelling_that_changes_one_with_two_and_undoes_itself_keeps_every_cancelling_of_two_parts_and_is_not_a_turn_of_the_whole
title: At eight visits a relabelling that changes one with two and undoes itself keeps every cancelling of two parts and is not a turn of the whole
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 twice, odd, faithful, size, back, preserves, zero, commutes, allPairs, first.
note: It relabels alternative preparations and is no physical hold. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheExchangeOfOneWithTwoOnSignedNumbersAndOnWordsOfEightVisits
import Theorems.Thm_APFVoid_Two_words_of_visits_read_alike_in_every_test_of_four_records_exactly_when_they_have_the_same_number_of_visits_and_the_same_signed_excess_and_every_excess_up_to_it_is_had
import Definitions.Def_APFVoid_TwoWordsAlikeInCompletedTestsAWordOfForwardAndVacantVisitsOfAGivenLengthAndTheWordTurnedOver

set_option autoImplicit false

noncomputable section

namespace Astra.Exchange046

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

theorem twice (k : ℤ) : swap (swap k)=k := by
  have h : k=1 ∨ k=2 ∨ k= -1 ∨ k= -2 ∨ (k≠1 ∧ k≠2 ∧ k≠ -1 ∧ k≠ -2) := by omega
  rcases h with rfl|rfl|rfl|rfl|⟨a,b,c,d⟩
  all_goals first | decide +kernel | simp [swap,a,b,c,d]

theorem odd (k : ℤ) : swap (-k)= -swap k := by
  unfold swap
  split_ifs <;> omega

theorem faithful {x y : ℤ} : swap x=swap y ↔ x=y :=
  ⟨fun e => by simpa only [twice] using congrArg swap e,congrArg _⟩

theorem size {p : Tape} (h : p.length=8) :
    (alt p).length=8 ∧ val (alt p)=swap (val p) := by
  have r := Balance046.bound p
  rw [h] at r
  apply Balance046.shown <;> unfold swap <;> split_ifs <;> omega

theorem back {p : Tape} (h : p.length=8) : same (alt (alt p)) p := by
  obtain ⟨a,b⟩ := size h
  rw [exactSame,(size a).1,(size a).2,b,twice,h]; exact ⟨rfl,rfl⟩

theorem preserves {p q : Tape} (h : p.length=8) (k : q.length=8) :
    same (alt p) (alt q) ↔ same p q := by
  rw [exactSame,exactSame,(size h).1,(size h).2,(size k).1,(size k).2,faithful,h,k]

theorem zero {p : Tape} (h : p.length=8) :
    blank (done (alt p)) ↔ blank (done p) := by
  rw [Balance046.zero,Balance046.zero,(size h).2]
  exact faithful (x:=val p) (y:=0)

theorem commutes {p : Tape} (h : p.length=8) :
    same (alt (rev p)) (rev (alt p)) := by
  have e := size ((opposite p).1.trans h)
  rw [exactSame,e.1,e.2,(opposite _).2,(opposite _).1,(opposite _).2,
    (size h).1,(size h).2,odd]
  exact ⟨rfl,rfl⟩

theorem allPairs {p q : Tape} (h : p.length=8) (k : q.length=8) :
    blank (done (alt p++alt q)) ↔ blank (done (p++q)) := by
  rw [Balance046.zero,Balance046.zero,together,together,(size h).2,(size k).2,
    ← eq_neg_iff_add_eq_zero,← odd,faithful,eq_neg_iff_add_eq_zero]

theorem first (k : ℕ) (h : k≤8) :
    val (alt (stretch 8 k))=swap k := by
  rw [(size (Balance046.length h)).2,value]

end Astra.Exchange046
