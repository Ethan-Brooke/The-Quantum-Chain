/-
name: APFVoid_A_finite_row_of_such_trials_with_a_stop_at_the_end_runs_exactly_when_it_is_a_full_set_of_legal_meetings_at_three_units_whatever_its_length
title: A finite row of such trials with a stop at the end runs exactly when it is a full set of legal meetings, at three units whatever its length
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 start, spent, follow, run, price, starts: no order and no list of pairs is given to the word.
note: The word names the edges it tries. That a word is chosen is not said of the room. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARowOfTrialsWithAStopTestAtTheEnd
import Theorems.Thm_APFVoid_One_trial_with_its_flight_runs_just_when_the_two_neighbours_may_meet_with_that_wait_and_leaves_the_line_with_the_two_exchanged_and_the_count_one_answer_on
import Definitions.Def_APFVoid_TheWordOfOneTrialWithItsFlight

set_option autoImplicit false

noncomputable section

namespace Astra.MeetAll096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointReading096 (finalRoom)

open JointFlight096 (Slot)

open Line096 LineWire096 ContactRun096

theorem start (t : Line) :
    Executes step (launchLine t) source (placed (finalRoom []) t) ∧ charge (launchLine t)=keys := by
  have b := JointFlight096.whole []
  have a := first t (finalRoom [])
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,b.1,a.1⟩,?_⟩
  rw [launchLine,charge_append,b.2,Finset.union_eq_left.mpr a.2.2.2]

theorem spent (t : Line) (us : List Try) : charge (word t us)=keys := by
  have h : charge (actions us) ⊆ keys := by
    induction us with
    | nil => exact endFee
    | cons u us ih =>
      rw [actions,charge_append]; exact Finset.union_subset (stepFee _) ih
  rw [word,charge_append,(start _).2,Finset.union_eq_left.mpr h]

theorem follow (us : List Try) (s z : Room) (l : List Slot) (h : s.1=(finalRoom l).1) :
    Executes step (actions us) s z ↔ ∃ e, Pass (tab s) us e ∧ z=finalRoom (stack e l) := by
  induction us generalizing s l with
  | nil =>
    rw [actions,endTest]
    have clean : (s.1,kept.2)=finalRoom l := Prod.ext h (booked l).symm
    constructor
    · rintro ⟨ok,rfl⟩; exact ⟨[],.finish _ ok,clean⟩
    · rintro ⟨e,k,rfl⟩
      cases k with
      | finish _ ok => exact ⟨ok,clean.symm⟩
  | cons u us ih =>
    rcases u with ⟨i,b⟩
    rw [actions,executes_append]
    constructor
    · rintro ⟨v,a,k⟩
      obtain ⟨test,rfl⟩ := (ContactRun096.exec _ _ _).mp a
      simp only [permits,Bool.and_eq_true,beq_iff_eq] at test
      obtain ⟨en,rfl⟩ := test
      obtain ⟨e,f,endAt⟩ := (ih _ _ (field s l h i)).mp k
      rw [carry] at f
      refine ⟨_,.next _ i en f,?_⟩
      simpa [stack] using endAt
    · rintro ⟨e,k,atEnd⟩
      cases k with
      | next _ _ en f =>
        refine ⟨_,(ContactRun096.exec _ _ _).mpr ⟨by simp [permits,en],rfl⟩,?_⟩
        apply (ih _ _ (field s l h i)).mpr
        rw [carry]
        exact ⟨_,f,by simpa [stack] using atEnd⟩

theorem run (t : Line) (us : List Try) (z : Room) :
    Executes step (word t us) source z ↔ ∃ e, Pass t us e ∧ z=finalRoom (e.reverse.map obs) := by
  have p := (start t).1
  have k := first t (finalRoom [])
  have q := follow us (placed (finalRoom []) t) z [] k.2.2.1
  rw [k.2.1] at q
  simp only [stack,List.append_nil] at q
  rw [word,executes_append,← q]
  constructor
  · rintro ⟨_,a,b⟩
    rwa [(Seeker.Pair083.reached83 _ a).symm.trans (Seeker.Pair083.reached83 _ p)] at b
  · exact fun h => ⟨_,p,h⟩

theorem price (t : Line) (us : List Try) (C : NNReal) :
    InClass C gTwo source ⟨gTwo,word t us⟩ ↔ (∃ e, Pass t us e) ∧ 3≤cap C gTwo := by
  have bill : (charge (word t us)).card=3 := by
    rw [spent,← (TwoRouteCounts096.supplied []).2]; exact TwoRouteCounts096.prefixCost _
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [bill]
  constructor
  · rintro ⟨⟨z,a⟩,b⟩
    obtain ⟨e,h,_⟩ := (run _ _ _).mp a
    exact ⟨⟨e,h⟩,b⟩
  · rintro ⟨⟨e,h⟩,b⟩
    exact ⟨⟨_,(run _ _ _).mpr ⟨_,h,rfl⟩⟩,b⟩

theorem starts (t : Line) (C : NNReal) :
    (∃ us, InClass C gTwo source ⟨gTwo,word t us⟩) ↔ 3≤cap C gTwo := by
  constructor
  · rintro ⟨us,h⟩; exact ((price _ _ _).mp h).2
  · intro h
    obtain ⟨us,e,k⟩ := canFinish t
    exact ⟨us,(price _ _ _).mpr ⟨⟨e,k⟩,h⟩⟩

end Astra.MeetAll096
