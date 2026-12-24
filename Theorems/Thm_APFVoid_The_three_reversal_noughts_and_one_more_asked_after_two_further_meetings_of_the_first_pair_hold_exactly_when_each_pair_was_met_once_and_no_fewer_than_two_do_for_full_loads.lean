/-
name: APFVoid_The_three_reversal_noughts_and_one_more_asked_after_two_further_meetings_of_the_first_pair_hold_exactly_when_each_pair_was_met_once_and_no_fewer_than_two_do_for_full_loads
title: The three reversal noughts and one more, asked after two further meetings of the first pair, hold exactly when each pair was met once, and no fewer than two do for full loads
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 scale, closed, challenge, criterion, exactly, parity, short, sharp: one round and two agree on every nought if one stops there.
note: No source asks for the fourth nought. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheThreeReversalNoughtsAndTheFourth
import Theorems.Thm_APFVoid_Which_later_runs_of_meetings_bring_the_sign_to_nought_gives_how_often_each_of_the_four_pairs_was_met_and_two_histories_agree_on_it_just_when_one_reorders_the_other
import Definitions.Def_APFVoid_TheFourSettingsOfTheComparingLoadAndTheNoughtsAHistoryHasWithEveryLaterRun

set_option autoImplicit false

noncomputable section

namespace Astra.RoundVoid096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open VoidCounts096 (skew quiet bank)

open OpenContact096

open Rounds096 (test)

open FirstRound096 (minimal qualifies)

theorem scale (n : ℕ) (x y : Family) :
    read (visits n) x y=(n:ℤ)*read block x y := by
  induction n with
  | zero => rw [visits,zero]; simp
  | succ n ih => rw [visits,combine,ih]; push_cast; ring

theorem closed (m n : ℕ) (hm : 0<m) (hn : 0<n) (x y : Family) :
    cancels (visits m) x y ↔ cancels (visits n) x y := by
  have em : (m:ℤ)≠0 := by omega
  have en : (n:ℤ)≠0 := by omega
  simp only [cancels,scale,mul_eq_zero,em,en,false_or]

theorem challenge (n m : ℕ) :
    skew a (List.replicate (2*m) a ++ visits n)=2*(m:ℤ)-2*(n:ℤ) := by
  rw [VoidCounts096.splitAt,VoidCounts096.plus,VoidCounts096.formula,
    LiveRounds096.each,LiveRounds096.number]; omega

/-- The fourth question also asks only for cancellation. The common challenge
    consists of two more uses of the (0,0) seat on the load [0,1] by [0,1]. -/
theorem criterion (t : Trace) : (reversals t ∧ check t) ↔ minimal t := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨n,len,r⟩ := (Rounds096.balanced 2 four.ge t).mp h
    change skew a (List.replicate 2 a ++ t)=0 at k
    rw [VoidCounts096.splitAt,VoidCounts096.plus,VoidCounts096.formula,r a] at k
    have e : n=1 := by omega
    exact (FirstRound096.criterion t).mpr (fun i => (r i).trans e)
  · intro h
    have once := (FirstRound096.criterion t).mp h
    refine ⟨h.1.2,?_⟩
    change skew a (List.replicate 2 a ++ t)=0
    rw [VoidCounts096.splitAt,VoidCounts096.plus,VoidCounts096.formula,once a,
      (FirstRound096.oncePass once).2]
    decide

theorem exactly (t : Trace) : (reversals t ∧ check t) ↔ allOnce t :=
  (criterion t).trans (FirstRound096.criterion t)

theorem parity (x z y w : Phase) : read block [x,z] [y,w] % 2=0 := by
  have odd (i : Site) : sign i [x,z] [y,w] % 2=1 := by
    have h (p : TwoInputs096.Pair) : answer p % 2 = 1 := by unfold answer; split <;> decide
    rw [full]; exact h _
  have k := odd a
  have m := odd b
  have n := odd c
  have j := odd d
  simp only [block,advance,zero]
  omega

/-- On any fixed full load, a strict difference of the two void answers
    requires at least twice the smaller round count in later contacts. -/
theorem short {m n : ℕ} (le : m≤n) (x z y w : Phase) (p : Trace)
    (few : p.length < 2*m) :
    cancels (p++visits m) [x,z] [y,w] ↔ cancels (p++visits n) [x,z] [y,w] := by
  simp only [cancels,combine,scale]
  have h := range p [x,z] [y,w]
  have j := parity x z y w
  by_cases e : read block [x,z] [y,w]=0
  · simp [e]
  have no (k : ℕ) (bound : m≤k) :
      read p [x,z] [y,w]+(k:ℤ)*read block [x,z] [y,w]≠0 := by
    have l : (p.length:ℤ)<2*(k:ℤ) := by omega
    rcases show read block [x,z] [y,w] ≤ -2 ∨ 2 ≤ read block [x,z] [y,w] by omega with q|q
    · have r := mul_le_mul_of_nonneg_left q (Int.natCast_nonneg k)
      omega
    · have r := mul_le_mul_of_nonneg_left q (Int.natCast_nonneg k)
      omega
  exact iff_of_false (no _ le_rfl) (no _ le)

theorem sharp {m n : ℕ} (lt : m<n) :
    ∃ p : Trace, p.length=2*m ∧ cancels (p++visits m) [0,1] [0,1] ∧
      ¬cancels (p++visits n) [0,1] [0,1] := by
  refine ⟨List.replicate (2*m) a,List.length_replicate,?_⟩
  change skew a _=0 ∧ skew a _≠0
  rw [challenge,challenge]; omega

end Astra.RoundVoid096
