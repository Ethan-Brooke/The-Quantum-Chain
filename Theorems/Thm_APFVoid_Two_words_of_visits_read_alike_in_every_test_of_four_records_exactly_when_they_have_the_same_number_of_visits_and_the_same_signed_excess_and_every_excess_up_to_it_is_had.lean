/-
name: APFVoid_Two_words_of_visits_read_alike_in_every_test_of_four_records_exactly_when_they_have_the_same_number_of_visits_and_the_same_signed_excess_and_every_excess_up_to_it_is_had
title: Two words of visits read alike in every test of four records exactly when they have the same number of visits and the same signed excess, and every excess up to it is had
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 threeSame, exactSame, zero, together, bound, opposite, reverseTwice, value, length, shown.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoWordsAlikeInCompletedTestsAWordOfForwardAndVacantVisitsOfAGivenLengthAndTheWordTurnedOver
import Theorems.Thm_APFVoid_With_one_place_filled_on_each_side_the_original_launch_runs_any_finite_word_of_forward_and_turned_and_vacant_visits_and_brings_the_cards_back_after_each
import Definitions.Def_APFVoid_ThreeKindsOfVisitToOneFilledPlaceTheWordTheyAreRunByAndWhatItReads

set_option autoImplicit false

noncomputable section

namespace Astra.Balance046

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

theorem threeSame (p q : Tape) : Spent096.same 1 (done p) (done q) :=
  (Spent096.terminal (Lone096.endAt p) (Lone096.endAt q) 1 three.ge).mpr
    (.inl (by rw [three]; norm_num))

theorem exactSame (p q : Tape) : same p q ↔ p.length=q.length ∧ val p=val q := by
  rw [same,Spent096.terminal (Lone096.endAt p) (Lone096.endAt q) 2 (by rw [four]; norm_num),
    or_iff_right (by rw [four]; norm_num),JointReading096.erased 2 four.ge,
    List.length_map,List.length_map]; rfl

theorem zero (p : Tape) : ReturnPass096.blank (done p) ↔ val p=0 := by
  have h := LevelTrial096.edges (Lone096.endAt p)
  have e := h.2.2
  rw [ReturnPass096.blank,h.1.csSup_eq,h.2.1.csSup_eq,val]; omega

theorem together (p q : Tape) : val (p++q)=val p+val q := by
  simp only [val,JointReading096.decoded 2 four.ge,List.map_append,List.sum_append]

theorem head (i : Tap) (p : Tape) : val (i::p)=unit (cell i)+val p := by
  simp only [val,JointReading096.decoded 2 four.ge,List.map_cons,List.sum_cons]

theorem nilVal : val []=0 := by rw [val,JointReading096.decoded 2 four.ge]; rfl

theorem bound (p : Tape) : -(p.length:ℤ)≤val p ∧ val p≤p.length := by
  induction p with
  | nil => simp [nilVal]
  | cons i p ih =>
    have v : -1 ≤ unit (cell i) ∧ unit (cell i)≤1 := by cases i <;> decide +kernel
    rw [head,List.length_cons]; omega

theorem opposite (p : Tape) : (rev p).length=p.length ∧ val (rev p)= -val p := by
  refine ⟨List.length_map _,?_⟩
  induction p with
  | nil => simp [rev,nilVal]
  | cons i p ih =>
    have v : unit (cell (mirror i))= -unit (cell i) := by cases i <;> decide +kernel
    change val (mirror i :: rev p)=_
    rw [head,head,v,ih]; omega

theorem reverseTwice (p : Tape) : rev (rev p)=p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change mirror (mirror i) :: rev (rev p)=_
    rw [ih]; cases i <;> rfl

theorem value (m k : ℕ) : val (stretch m k)=k := by
  have a (j : ℕ) : val (List.replicate j up)=j := by
    induction j with
    | zero => exact nilVal
    | succ j ih =>
      rw [List.replicate_succ,head,ih,show unit (cell up)=1 by decide +kernel]; omega
  have z (j : ℕ) : val (List.replicate j rest)=0 := by
    induction j with
    | zero => exact nilVal
    | succ j ih =>
      rw [List.replicate_succ,head,ih]; rfl
  rw [stretch,together,a,z,add_zero]

theorem length {m k : ℕ} (h : k≤m) : (stretch m k).length=m := by
  simp only [stretch,List.length_append,List.length_replicate]; omega

theorem shown (m : ℕ) (k : ℤ) (lo : -(m:ℤ)≤k) (hi : k≤m) :
    (form m k).length=m ∧ val (form m k)=k := by
  have h : k.natAbs≤m := by omega
  unfold form
  split
  · rw [(opposite _).1,(opposite _).2,length h,value]; omega
  · rw [length h,value]; omega

end Astra.Balance046
