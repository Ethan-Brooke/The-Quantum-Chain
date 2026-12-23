/-
name: APFVoid_with_four_headings_and_the_first_two_stops_given_keeping_one_raw_answer_through_the_three_stops_is_the_shared_turn
title: With four headings and the first two stops given, keeping one raw answer through the three stops is the shared turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. raw13: one raw cell is read at each stop by a paid question.
 2. transferIff: for a reading that adds, exchange leaves alone, right at the first two stops and one of the four headings at the third, its value tells that cell at the three stops exactly when it has one shared turn.
 3. scope: that cell is no reading of the array on all sixteen settings.
note: That the value keeps the answer is a premise. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheRawAnswerOfOneCellAtTheThreeStops
import Theorems.Thm_APFVoid_the_product_and_its_rival_are_both_shown_and_kept_with_the_whole_task_and_one_later_question_tells_them_apart_only_at_the_third_stop
import Definitions.Def_APFVoid_TheDisplayOfTheProductOrItsRivalAndWhatIsKept

set_option autoImplicit false

namespace Astra.DutyDecision316

open APFOne APFPaper1.Continuation APFSib.JointSheets

open Seeker.Dispatch (Room)

open Seeker.Meet317 (Local)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Astra.CommonRead316 Astra.HeldCross316 Astra.DutyTrace316 Astra.DutyRooms316 Astra.DutyReaders316

open Astra.NumericalInteractions316

theorem raw13 {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) (j : Fin 3) (h : CommonRead316.signs s = cut j) :
    (InClass C gTwo x ⟨gTwo,w.append (Astra.RawCrossed316.query 13)⟩ ↔ seen13 j = true) ∧
    (seen13 j = true → Seeker.Persistence307.paid C hr x (w.append (Astra.RawCrossed316.query 13)) s) := by
  have e : answers s 13 = seen13 j := congrArg (fun a : Setting => a.2.1) h
  have test := query (Seeker.Meet317.weaken p) p.2.2.1.2.1 13
  rwa [e] at test

/-- On precisely these three cuts, preserving the already available cell-13
    answer in the reported scalar is equivalent to the shared-turn clause. -/
theorem transferIff (R : JointM →+ GaussianInt) (sw : ∀ A, R A.transpose = R A)
    (start : R (array (cut 0)) = headings 0) (mid : R (array (cut 1)) = headings 1)
    (range : ∃ h, R (array (cut 2)) = headings h) :
    (∃ decode : GaussianInt → Bool, ∀ j, decode (R (array (cut j))) = seen13 j) ↔
      ∀ A, R (knockSecond A) = R (knockFirst A) := by
  constructor
  · rintro ⟨f,ok⟩
    have sep : R (array (cut 2)) ≠ R (array (cut 0)) := by
      intro eq
      have bad := (ok 2).symm.trans ((congrArg f eq).trans (ok 0))
      exact (show seen13 2 ≠ seen13 0 from by decide) bad
    have last := (lastOfFour R sw start mid range).mp sep
    have steps := (switchTest R sw turn quarterTurn).mp
      ⟨mid.trans ((show headings 1 = turn (headings 0) from by decide).trans (congrArg turn start).symm),
       last.trans ((show headings 2 = turn (headings 1) from by decide).trans (congrArg turn mid).symm)⟩
    have cancel (z : GaussianInt) (e : z + z = 0) : z = 0 := by
      have a := congrArg Zsqrtd.re e
      have b := congrArg Zsqrtd.im e
      apply Zsqrtd.ext <;> simp at a b ⊢ <;> omega
    exact (majority R sw turn quarterTurn cancel (by rw [steps]; decide)).2
  · intro share
    have e := share (array (cut 1))
    have g : knockSecond (array (cut 1)) = array (cut 2) ∧
        knockFirst (array (cut 1)) = -array (cut 0) := by decide
    rw [g.1,g.2,map_neg,start] at e
    refine ⟨fun z => decide (z ≠ headings 2),?_⟩
    intro j
    fin_cases j
    · change decide (R (array (cut 0)) ≠ headings 2) = seen13 0
      rw [start]; decide
    · change decide (R (array (cut 1)) ≠ headings 2) = seen13 1
      rw [mid]; decide
    · change decide (R (array (cut 2)) ≠ headings 2) = seen13 2
      rw [e]; decide

theorem scope : ¬ ∃ f : JointM → Bool, ∀ a : Setting, f (array a) = a.2.1 := by
  rintro ⟨f,h⟩
  let a : Setting := ((true,true),(true,true))
  let b : Setting := ((false,false),(false,false))
  have same : array a = array b := by decide
  exact (show a.2.1 ≠ b.2.1 from by decide) ((h a).symm.trans ((congrArg f same).trans (h b)))

end Astra.DutyDecision316
