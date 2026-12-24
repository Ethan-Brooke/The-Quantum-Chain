/-
name: APFVoid_one_fixed_question_across_the_two_rings_runs_only_at_the_third_stop_and_a_four_heading_reading_keeps_its_answer_exactly_with_the_shared_turn
title: One fixed question across the two rings runs only at the third stop, and a four-heading reading keeps its answer exactly with the shared turn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. truth: the question is whether each of two marks of the one differs from one of the other; it is yes exactly where the product is -2i, it is the same with the two changed over, and at the stops only at the third.
 2. available, original, originalService: it is asked on the raw room by one wire and one question, at each stop, after the keeper and after any number of services.
 3. preservesIff: a reading that adds, exchange leaves alone, right at the first two stops and one of four headings at the third, tells that answer on all sixteen settings exactly when it has one shared turn.
note: That the joint's reading keeps the answer is a premise. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AQuestionAcrossTheTwoRingsAndTheWireThatAsksIt
import Theorems.Thm_APFVoid_with_four_headings_and_the_first_two_stops_given_keeping_one_raw_answer_through_the_three_stops_is_the_shared_turn
import Definitions.Def_APFVoid_TheRawAnswerOfOneCellAtTheThreeStops

set_option autoImplicit false

namespace Astra.JointContact316

open LawsOfForm APFOne APFPaper1.Continuation APFSib.JointSheets

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Meet317 (Local Lead wireAt runAt see)

open Astra.CommonRead316 Astra.DutyTrace316 Astra.KnockAfterKeeper316

open Astra.ExchangeMates316.Families (product)

open Astra.DutyReaders316 (answers)

open Astra.NumericalInteractions316 (turn)

theorem truth : (∀ a : Setting, contact a = decide (product (array a) = headings 2)) ∧
    (∀ a : Setting, contact (a.2,a.1) = contact a) ∧
    (∀ j : Fin 3, contact (cut j) = decide (j = 2)) := by decide

/-- One terminal trial before any numerical display has been selected. -/
theorem available {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : Seeker.Persistence307.paid C hr x w s) :
    (InClass C gTwo x ⟨gTwo,w.append test⟩ ↔ contact (CommonRead316.signs s) = true) ∧
    (contact (CommonRead316.signs s) = true →
      Seeker.Persistence307.paid C hr x (w.append test) (runAt panel s)) := by
  have q := Seeker.Meet317.applyWire p panel (fun _ => rfl)
  have own : drawn (runAt panel s) := by intro k; fin_cases k <;> rfl
  have h : answers (runAt panel s) 0 = contact (CommonRead316.signs s) := by
    change see s (Seeker.Test231.allOf _ _) = _
    rw [Seeker.Meet317.both,interpretation,interpretation]
    simp only [mismatch,xorGate,Gate.eval]
    rfl
  have res := Astra.DutyReaders316.query q own 0
  rw [h] at res
  simpa only [test,Word.append_assoc] using res

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := Seeker.Source241.initial (Astra.Launch316.realInput side)
    ∃ (w : Local) (s : Room), ∀ j : Fin 3,
      let v := DutyRooms316.word w j
      let t := DutyRooms316.room s j
      paid C hr x v t ∧
      (InClass C gTwo x ⟨gTwo,v.append test⟩ ↔ j = 2) ∧
      (j = 2 → Seeker.Persistence307.paid C hr x (v.append test) (runAt panel t)) := by
  intro x
  obtain ⟨w,s,cuts⟩ := DutyRooms316.cuts C hc hr side
  refine ⟨w,s,fun j => ?_⟩
  obtain ⟨p,_,_,sig,_⟩ := cuts j
  have probe := available (Seeker.Meet317.weaken p)
  rw [sig,truth.2.2,decide_eq_true_eq] at probe
  exact ⟨p,probe⟩

private theorem sameSigns {s z : Room} (h : ∀ j : Fin 18, answers z j = answers s j) :
    CommonRead316.signs z = CommonRead316.signs s :=
  Prod.ext (Prod.ext (h 4) (h 8)) (Prod.ext (h 13) (h 17))

/-- The literal keeper and every positive count of registered renewals preserve
    this exact terminal comparison of the raw preparation. -/
theorem originalService {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (hc : 1 ≤ C) (p : paid C hr x w s) (g : Renewal319.namedGrid s) (n : ℕ) :
    let k := (pKeepTwo APFOne.TicksBeforePair.site).val.2
    let r := Seeker.Repeat098.repeatWord98 n
    (InClass C gTwo x ⟨gTwo,(w.append k).append test⟩ ↔ contact (CommonRead316.signs s) = true) ∧
    (InClass C gTwo x ⟨gTwo,(w.append r).append test⟩ ↔ contact (CommonRead316.signs s) = true) := by
  obtain ⟨held,flags,z,_,renewed,cells⟩ := DutyRooms316.service hc p g n
  have a := (available held).1
  have b := (available renewed).1
  rw [sameSigns (fun i => congrArg value (flags i))] at a
  rw [sameSigns cells] at b
  exact ⟨a,b⟩

private theorem sameValues (R : JointM →+ GaussianInt) (sw : ∀ A, R A.transpose = R A)
    (base : ∀ j, R (array (cut j)) = product (array (cut j))) (a : Setting) :
    R (array a) = product (array a) := by
  have ps (A : JointM) : product A.transpose = product A := by
    apply Zsqrtd.ext <;> simp [product,productReading,Matrix.transpose_apply,add_comm]
  have cover : ∀ t : Setting, ∃ j : Fin 3, let M := array (cut j)
      array t = M ∨ array t = M.transpose ∨ array t = -M ∨ array t = -M.transpose := by decide
  obtain ⟨j,h⟩ := cover a
  rcases h with e|e|e|e <;> rw [e] <;> simp only [map_neg,sw,ps,base]

/-- The same decoder must recover this one joint answer on all sixteen ordered
    preparations. No additional single-member or path-labelled tests are used. -/
theorem preservesIff (R : JointM →+ GaussianInt) (sw : ∀ A, R A.transpose = R A)
    (first : R (array (cut 0)) = headings 0) (second : R (array (cut 1)) = headings 1)
    (range : ∃ h, R (array (cut 2)) = headings h) :
    (∃ decode : GaussianInt → Bool, ∀ a : Setting, decode (R (array a)) = contact a) ↔
      ∀ A, R (knockSecond A) = R (knockFirst A) := by
  constructor
  · rintro ⟨f,read⟩
    have unequal : R (array (cut 2)) ≠ R (array (cut 0)) := by
      intro e
      exact (show contact (cut 2) ≠ contact (cut 0) from by decide)
        ((read _).symm.trans ((congrArg f e).trans (read _)))
    have last := (lastOfFour R sw first second range).mp unequal
    apply (DutyDecision316.transferIff R sw first second range).mp
    refine ⟨fun z => decide (z ≠ headings 2),?_⟩
    intro j
    fin_cases j
    · change decide (R (array (cut 0)) ≠ headings 2) = _; rw [first]; decide
    · change decide (R (array (cut 1)) ≠ headings 2) = _; rw [second]; decide
    · change decide (R (array (cut 2)) ≠ headings 2) = _; rw [last]; decide
  · intro share
    have eq := share (array (cut 1))
    have g : knockSecond (array (cut 1)) = array (cut 2) ∧
        knockFirst (array (cut 1)) = -array (cut 0) := by decide
    rw [g.1,g.2,map_neg,first] at eq
    have base (j : Fin 3) : R (array (cut j)) = product (array (cut j)) := by
      fin_cases j <;> first | exact first | exact second | exact eq
    exact ⟨fun z => decide (z = headings 2),fun a => by rw [sameValues R sw base a,truth.1]⟩

end Astra.JointContact316
