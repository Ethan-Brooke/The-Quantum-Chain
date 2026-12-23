/-
name: APFSeeker_any_finite_list_of_such_questions_runs_on_the_original_served_trial_exactly_when_every_answer_matches_and_the_whole_costs_the_three_original_keys
title: Any finite list of such questions runs on the original served trial exactly when every answer matches, and the whole costs the three original keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker (355), Closet branch seeker/355-two-place-receiver-20261221, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A list of questions with their answers, asked one after another, runs exactly when every answer is right, and ends where it began.
 2. After any paid history to a held cut, the list can be added in the class exactly when every answer is right, and the bill stays at
    the three original keys.
 3. This holds on the named trial from each of the two original starts, with the original joint, word, writer, carrier, keeper and
    full task.
note: The list and its answers are supplied. No failed question is recorded, and nothing here chooses the answers. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_AListOfQuestionsAskedOneAfterAnother
import Theorems.Thm_APFSeeker_any_question_drawn_on_the_three_place_result_is_drawn_form_by_form_on_the_two_original_rings_and_is_asked_there_by_a_word_that_restores_the_whole_room
import Definitions.Def_APFSeeker_TheQuestionsOfTheThreePlaceResultDrawnOnTheTwoOriginalRings

set_option autoImplicit false

namespace Seeker.Query355

open LawsOfForm APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Domain089 (afterService89 serveThenSettle89)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Return (cls satisfies)

open Seeker.Prediction312 (respects)

open APFOne.TurnWriter

open APFOne.OccupiedFlight (charge charge_append)

theorem serial (s : Room) (a : Form) (hs : s.2.1 0 = a) (L : List Request) (t : Room) :
    Executes step (tests a L) s t ↔ matchesAll s L ∧ t = s := by
  induction L with
  | nil =>
    simp [tests, Executes, matchesAll, eq_comm]
  | cons q tail ih =>
    rw [tests, executes_append]
    constructor
    · rintro ⟨y,go,next⟩
      obtain ⟨eq,rfl⟩ := (run _ _ _ _ _ hs).mp go
      obtain ⟨ok,fin⟩ := ih.mp next
      exact ⟨by simpa [matchesAll] using And.intro eq ok, fin⟩
    · rintro ⟨good,fin⟩
      refine ⟨s,(run _ _ _ _ _ hs).mpr ⟨good q (by simp),rfl⟩,ih.mpr ⟨?_,fin⟩⟩
      exact fun p hp => good p (List.mem_cons_of_mem _ hp)

theorem allCost (a : Form) (L : List Request) : charge (tests a L) ⊆ keys := by
  induction L with
  | nil => exact Finset.empty_subset _
  | cons q tail ih =>
    rw [tests,charge_append]
    exact Finset.union_subset (cost _ _ _) ih

theorem paidTests {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : Self232.paid C hr x w s) (a : Form) (hs : s.2.1 0 = a) (L : List Request) :
    InClass C gTwo x ⟨gTwo,w.append (tests a L)⟩ ↔ matchesAll s L ∧
      Persistence307.paid C hr x (w.append (tests a L)) s := by
  constructor
  · intro adm
    obtain ⟨⟨y,go⟩,_⟩ := (p.2.2.2.2.2 _).mp adm
    obtain ⟨ok,ey⟩ := (serial s a hs L y).mp go
    subst y
    exact ⟨ok, Meet317.attach (Meet317.weaken p) _ s.2 go p.2.2.1.2.1 (allCost _ _)⟩
  · exact fun h => h.2.2.1

theorem forLists {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : Self232.paid C hr x w s) (L : List Request) :
    let history := w.append (tests (s.2.1 0) L)
    (InClass C gTwo x ⟨gTwo,history⟩ ↔ matchesAll s L) ∧
    (matchesAll s L → Persistence307.paid C hr x history s) := by
  intro history
  have yes (ok : matchesAll s L) : Persistence307.paid C hr x history s :=
    Meet317.attach (Meet317.weaken p) (tests (s.2.1 0) L) s.2
      ((serial s (s.2.1 0) rfl L s).mpr ⟨ok,rfl⟩) p.2.2.1.2.1 (allCost _ _)
  exact ⟨⟨fun a => ((paidTests p _ rfl L).mp a).1, fun ok => (yes ok).2.1⟩,yes⟩

/-- Once the known listed scratch form is fixed, all requests use that one
restoration. A matching list, of any finite length, is one executed history. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := start site b named83
    let s := afterService89 named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    Self232.paid C hr x serveThenSettle89 s ∧
    ∀ L : List Request,
      let history := serveThenSettle89.append (tests (s.2.1 0) L)
      (InClass C gTwo x ⟨gTwo,history⟩ ↔ matchesAll s L) ∧
      (matchesAll s L → Persistence307.paid C hr x history s) := by
  intro hr x s
  obtain ⟨aa,m,adm,exe,wr,cl,keep,task,p,_⟩ := Certain316.named C hc b
  exact ⟨aa,m,adm,exe,wr,cl,keep,task,p,forLists p⟩

end Seeker.Query355
