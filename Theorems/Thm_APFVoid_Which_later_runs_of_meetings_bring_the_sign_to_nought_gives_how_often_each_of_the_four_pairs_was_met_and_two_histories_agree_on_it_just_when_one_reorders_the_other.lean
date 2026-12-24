/-
name: APFVoid_Which_later_runs_of_meetings_bring_the_sign_to_nought_gives_how_often_each_of_the_four_pairs_was_met_and_two_histories_agree_on_it_just_when_one_reorders_the_other
title: Which later runs of meetings bring the sign to nought gives how often each of the four pairs was met, and two histories agree on it just when one reorders the other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 lamp, splitAt, formula, plus, minus, offset, comparison, fourCells, exactCounts, deletion, permuted: so no meeting can be left out unseen.
note: That a reading must carry every later nought is a premise. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheFourSettingsOfTheComparingLoadAndTheNoughtsAHistoryHasWithEveryLaterRun
import Theorems.Thm_APFVoid_A_run_with_further_meetings_is_the_first_run_followed_by_one_and_the_same_later_word_for_every_history_which_runs_at_three_records_and_its_sign_is_the_sum_of_the_two
import Definitions.Def_APFVoid_TheSignOfARunOfMeetingsOnALoadWhetherItIsNoughtAndTheLaterWord

set_option autoImplicit false

noncomputable section

namespace Astra.VoidCounts096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open OpenContact096

theorem lamp (i j : Site) : sign j (bank i.1) (bank i.2) = if j=i then 1 else -1 := by
  rcases i with ⟨l,r⟩
  rcases j with ⟨u,v⟩
  cases l <;> cases r <;> cases u <;> cases v <;> decide +kernel

theorem splitAt (i : Site) (p t : Trace) :
    skew i (p++t)=skew i p+skew i t := combine _ _ _ _

theorem formula (i : Site) (t : Trace) : skew i t=2*(t.count i:ℤ)-t.length := by
  unfold skew
  induction t with
  | nil => simp [zero]
  | cons j t ih =>
    rw [advance,lamp,List.count_cons,List.length_cons,ih]
    by_cases e : j=i <;> simp [e] <;> omega

theorem plus (i : Site) (m : ℕ) : skew i (List.replicate m i)=m := by
  rw [formula,List.length_replicate]
  simp; omega

theorem minus (i : Site) (m : ℕ) : skew i (List.replicate m (other i))= -(m:ℤ) := by
  have ne : other i≠i := by rcases i with ⟨x,y⟩; cases x <;> simp [other]
  rw [formula,List.length_replicate]
  have no : (List.replicate m (other i)).count i=0 := by
    apply List.count_eq_zero_of_not_mem
    simp [Ne.symm ne]
  rw [no]; simp

theorem offset (i : Site) (t : Trace) : skew i (complement i t)= -skew i t := by
  unfold complement
  dsimp only
  split
  · rw [plus]; omega
  · rw [minus]; omega

theorem comparison (i : Site) (t u : Trace) :
    quiet i (complement i t ++ u) ↔ skew i u=skew i t := by
  change skew i _=0 ↔ _
  rw [splitAt,offset]; omega

theorem fourCells (t : Trace) :
    t.length=t.count a + t.count b + t.count c + t.count d := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    rcases i with ⟨x,y⟩
    cases x <;> cases y <;> simp [a,b,c,d] at ih ⊢ <;> omega

theorem exactCounts (t u : Trace) :
    zeroProfile t=zeroProfile u ↔ ∀ i : Site, t.count i=u.count i := by
  constructor
  · intro eq
    have same (i : Site) : skew i t=skew i u := by
      have z : zeroProfile t i (complement i t) := (comparison i t t).mpr rfl
      rw [eq] at z
      exact ((comparison i t u).mp z).symm
    intro i
    have h := same i
    have k := same a
    have m := same b
    have n := same c
    have j := same d
    simp only [formula] at h k m n j
    have s := fourCells t
    have r := fourCells u
    omega
  · intro h
    have e : t.length=u.length := by
      rw [fourCells t,fourCells u,h a,h b,h c,h d]
    funext i p
    change (skew i (p++t)=0) = (skew i (p++u)=0)
    rw [splitAt,splitAt,formula i t,formula i u,h i,e]

theorem deletion {s t : Trace} (sub : s.Sublist t) :
    zeroProfile s=zeroProfile t ↔ s=t := by
  constructor
  · intro e
    have h := (exactCounts s t).mp e
    apply sub.eq_of_length_le
    rw [fourCells t,fourCells s,h a,h b,h c,h d]
  · rintro rfl; rfl

theorem permuted (s t : Trace) :
    zeroProfile s=zeroProfile t ↔ s.Perm t := by
  rw [exactCounts,List.perm_iff_count]

end Astra.VoidCounts096
