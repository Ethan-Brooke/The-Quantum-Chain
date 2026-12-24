/-
name: APFVoid_Counting_a_meeting_made_twice_as_made_once_can_hold_of_a_reading_that_carries_every_later_nought_only_for_the_empty_history_though_it_holds_of_parallel_calls
title: Counting a meeting made twice as made once can hold of a reading that carries every later nought only for the empty history, though it holds of parallel calls
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 present, support, calledAgain, needsCounts, noCalling, gap, obstruction: so calling again is not a rule for meetings carried out one after another.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheMeetingsOfAHistoryAsMarksSideBySide
import Theorems.Thm_APFVoid_The_three_reversal_noughts_and_one_more_asked_after_two_further_meetings_of_the_first_pair_hold_exactly_when_each_pair_was_met_once_and_no_fewer_than_two_do_for_full_loads
import Definitions.Def_APFVoid_TheThreeReversalNoughtsAndTheFourth

set_option autoImplicit false

noncomputable section

namespace Astra.Calling096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open LawsOfForm

open VoidCounts096 (zeroProfile quiet)

open FirstRound096 (qualifies minimal)

theorem present (f : Site → Form) (t : Trace) :
    value (form f t)=true ↔ ∃ i∈t, value (f i)=true := by
  induction t with
  | nil => simp [form,value]
  | cons i t ih =>
    change (value (f i) || value (form f t))=true ↔ _
    rw [Bool.or_eq_true,ih]
    simp

theorem support (s t : Trace) : parallel s=parallel t ↔ ∀ i, i∈s ↔ i∈t := by
  constructor
  · intro eq i
    let f : Site → Form := fun j => if j=i then .cross .blank else .blank
    have k (u : Trace) : parallel u f=true ↔ i∈u := by
      rw [parallel,present]
      have one (j : Site) : value (f j)=true ↔ j=i := by
        by_cases h : j=i <;> simp [f,h,value]
      simp only [one]
      simp
    rw [← k s,← k t,eq]
  · intro h
    funext f
    apply Bool.eq_iff_iff.mpr
    rw [parallel,parallel,present,present]
    exact exists_congr fun j => and_congr (h j) Iff.rfl

theorem calledAgain (t : Trace) : parallel (t++t)=parallel t := by
  apply (support _ _).mpr
  intro i; simp

/-- Any reading that still predicts void under common future contacts must
    distinguish the visit counts. No assumption about its output type. -/
theorem needsCounts {A : Type*} (R : Trace → A)
    (sameNext : ∀ p s t, R s=R t → R (p++s)=R (p++t))
    (answers : ∀ i s t, R s=R t → (quiet i s ↔ quiet i t))
    {s t : Trace} (eq : R s=R t) : s.Perm t := by
  apply (VoidCounts096.permuted _ _).mp
  funext i p
  exact propext (answers i _ _ (sameNext p _ _ eq))

theorem noCalling {A : Type*} (R : Trace → A)
    (sameNext : ∀ p s t, R s=R t → R (p++s)=R (p++t))
    (answers : ∀ i s t, R s=R t → (quiet i s ↔ quiet i t))
    (t : Trace) (eq : R (t++t)=R t) : t=[] := by
  have h := (needsCounts R sameNext answers eq).length_eq
  rw [List.length_append] at h
  exact List.length_eq_zero_iff.mp (by omega)

theorem gap {s t : Trace} (p : qualifies s) (q : qualifies t)
    (lt : s.length<t.length) : s.length+4≤t.length := by
  obtain ⟨m,k,_⟩ := (Rounds096.balanced 2 four.ge s).mp p.2
  obtain ⟨n,l,_⟩ := (Rounds096.balanced 2 four.ge t).mp q.2
  omega

theorem obstruction :
    parallel (visits 2)=parallel (visits 1) ∧
    (∀ x y, OpenContact096.cancels (visits 2) x y ↔ OpenContact096.cancels (visits 1) x y) ∧
    (∀ x y, FirstRound096.future (line (visits 2) x y)=FirstRound096.future (line (visits 1) x y)) ∧
    qualifies (visits 2) ∧ ¬minimal (visits 2) ∧ minimal (visits 1) ∧
    (visits 1).Sublist (visits 2) ∧
    (∀ s : Trace, 5≤s.length → s.length<8 → ¬qualifies s) ∧
    zeroProfile (visits 2)≠zeroProfile (visits 1) := by
  have ok : qualifies (visits 2) := by
    refine ⟨?_,(Rounds096.balanced 2 four.ge _).mpr ⟨2,LiveRounds096.number _,LiveRounds096.each _⟩⟩
    rw [Rounds096.size 2 four.ge,LiveRounds096.number]; decide
  refine ⟨calledAgain block,RoundVoid096.closed 2 1 (by decide) (by decide),
    fun x y => FirstRound096.oneValue x y _ _,ok,?_,
    (FirstRound096.criterion _).mpr (LiveRounds096.each 1),List.sublist_append_right _ _,?_,?_⟩
  · intro h
    have e := (FirstRound096.criterion _).mp h a
    rw [LiveRounds096.each] at e; contradiction
  · intro s lo hi p
    have k := gap p ok (by rw [LiveRounds096.number]; omega)
    rw [LiveRounds096.number] at k; omega
  · intro eq
    have h := (VoidCounts096.exactCounts _ _).mp eq a
    rw [LiveRounds096.each,LiveRounds096.each] at h; contradiction

end Astra.Calling096
