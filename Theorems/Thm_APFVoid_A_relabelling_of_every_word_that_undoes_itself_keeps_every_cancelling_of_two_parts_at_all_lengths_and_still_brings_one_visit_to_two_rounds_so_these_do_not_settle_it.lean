/-
name: APFVoid_A_relabelling_of_every_word_that_undoes_itself_keeps_every_cancelling_of_two_parts_at_all_lengths_and_still_brings_one_visit_to_two_rounds_so_these_do_not_settle_it
title: A relabelling of every word that undoes itself keeps every cancelling of two parts at all lengths and still brings one visit to two rounds, so these do not settle it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 bounds, invert, run, undo, preserves, commutes, all, eight, misses.
note: It relabels alternative preparations and is no physical hold. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheRelabellingOfEveryWordByItsLengthAndItsSignedExcess
import Theorems.Thm_APFVoid_After_the_exchange_of_one_with_two_the_two_ways_of_making_up_the_same_total_stand_apart_and_one_question_of_the_signal_at_seventy_four_tells_them_at_four_records
import Theorems.Thm_APFVoid_A_change_of_words_and_its_undoing_that_do_not_see_where_a_word_is_cut_in_two_keep_the_number_of_visits_and_carry_one_visit_only_to_a_history_with_the_fourth_nought
import Definitions.Def_APFVoid_OneAndOneAndTwoAndNoughtAfterTheExchange
import Definitions.Def_APFVoid_AChangeThatDoesNotSeeWhereAWordIsCutAndAChangeThatUndoesAnother

set_option autoImplicit false

noncomputable section

namespace Astra.AllPairs046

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

open Exchange046 (swap)

open Balance046 (form shown bound)

theorem bounds (n : ℕ) (k : ℤ) (a : -(n:ℤ)≤k) (b : k≤n) :
    -((width n k):ℤ) ≤ swap k ∧ swap k ≤ width n k := by
  unfold width left right swap
  split_ifs <;> omega

theorem invert (n : ℕ) (k : ℤ) (a : -(n:ℤ)≤k) (b : k≤n) :
    width (width n k) (swap k)=n := by
  have h : k=1 ∨ k=2 ∨ k= -1 ∨ k= -2 ∨ (k≠1 ∧ k≠2 ∧ k≠ -1 ∧ k≠ -2) := by omega
  rcases h with rfl|rfl|rfl|rfl|⟨i,j,l,o⟩
  · change right (left n)=n
    unfold right left; split_ifs <;> omega
  · change left (right n)=n
    unfold right left; split_ifs <;> omega
  · change right (left n)=n
    unfold right left; split_ifs <;> omega
  · change left (right n)=n
    unfold right left; split_ifs <;> omega
  · simp [width,swap,i,j,l,o]

theorem run (p : Tape) :
    (change p).length=width p.length (val p) ∧ val (change p)=swap (val p) := by
  have b := bounds _ _ (bound p).1 (bound p).2
  exact shown _ _ b.1 b.2

theorem undo : Cut046.undoes change change := by
  intro p
  rw [exactSame,(run (change p)).1,(run (change p)).2,(run p).1,(run p).2,Exchange046.twice]
  exact ⟨invert _ _ (bound p).1 (bound p).2,rfl⟩

theorem preserves (p q : Tape) : same (change p) (change q) ↔ same p q := by
  rw [exactSame,exactSame,(run p).1,(run q).1,(run p).2,(run q).2,Exchange046.faithful]
  constructor
  · rintro ⟨h,k⟩
    have a := invert _ _ (bound p).1 (bound p).2
    rw [h,k,invert _ _ (bound q).1 (bound q).2] at a
    exact ⟨a.symm,k⟩
  · rintro ⟨h,k⟩
    rw [h,k];exact ⟨rfl,rfl⟩

theorem commutes (p : Tape) : same (change (rev p)) (rev (change p)) := by
  rw [exactSame,(run _).1,(run _).2,(opposite p).1,(opposite p).2,
    (opposite _).1,(opposite _).2,(run p).1,(run p).2,Exchange046.odd]
  refine ⟨?_,rfl⟩
  unfold width; split_ifs <;> omega

theorem all (p q : Tape) : blank (done (change p++change q)) ↔ blank (done (p++q)) := by
  rw [Compare046.pair,Compare046.pair,(run p).2,(run q).2,
    ← eq_neg_iff_add_eq_zero,← Exchange046.odd,Exchange046.faithful,eq_neg_iff_add_eq_zero]

theorem eight {p : Tape} (e : p.length=8) : change p=Exchange046.alt p := by
  have a : width 8 (val p)=8 := by unfold width;split_ifs <;> rfl
  rw [change,e,a]; rfl

theorem misses : Isolated046.supplies (visits 2) change ∧ ¬Cut046.slide change := by
  have u : Isolated046.supplies (visits 2) change := by
    unfold Isolated046.supplies
    rw [show (visits 2).length=8 by rfl,eight (Balance046.length (by decide : 1≤8))]
    exact Separation046.actual.1
  refine ⟨u,?_⟩
  intro h
  exact Separation046.actual.2.2 ((Cut046.criterion Separation046.actual.2.1
    (by decide +kernel)).mpr ⟨change,change,h,h,undo,undo,u⟩)

end Astra.AllPairs046
