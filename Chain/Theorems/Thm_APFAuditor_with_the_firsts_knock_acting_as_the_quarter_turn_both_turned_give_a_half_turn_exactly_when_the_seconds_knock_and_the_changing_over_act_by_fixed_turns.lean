/-
name: APFAuditor_with_the_firsts_knock_acting_as_the_quarter_turn_both_turned_give_a_half_turn_exactly_when_the_seconds_knock_and_the_changing_over_act_by_fixed_turns
title: With the first's knock acting as the quarter turn, both turned give a half turn exactly when the second's knock and the changing over act by fixed turns
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 238, 21 December 2026, Closet auditor/238, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On a one-ring answer.
 1. cancelSpin, other, symmetry, pinned: then the second's knock is the quarter turn too, the changing over does nothing, and two knocks are told from none.
 2. iff235: so record 235's sentence and "a hold of a member is a hold of the answer" are one condition here.
 3. withoutFirst: without the first's quarter turn, both turned can give a half turn, and two knocks be told from none, with no fixed turns.
note: The Auditor classes the condition as a premise about the world under record 222. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AOneRingAnswerWithTheFirstsKnockAsTheQuarterTurnAndATableThatFailsWithoutIt
import Theorems.Thm_APFAuditor_if_the_seconds_knock_and_the_changing_over_each_act_on_a_one_ring_answer_by_a_fixed_turn_the_changing_over_does_nothing_and_the_answer_is_the_product
import Definitions.Def_APFAuditor_AOneRingAnswerOnWhichTheSecondsKnockAndTheChangingOverActByFixedTurns

set_option autoImplicit false

namespace Seeker.Audit238

open Seeker.Audit237 Seeker.Audit236 Seeker.Cancel321 Seeker.Cycle326

open Seeker.Pack320 Seeker.Meet317 Seeker.Close318 Seeker.Trial320

open Seeker.Effects321 Seeker.Duty321 Seeker.Dispatch

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open APFSib.JointSheets

variable {R : Pattern → Signs}

theorem cancelSpin (a b : Signs) (h : spin a = spin b) : a = b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> first | rfl | contradiction

theorem other (f : first R) (h : like R) (a b : Signs) :
    R (a,spin b) = spin (R (a,b)) :=
  cancelSpin _ _ ((f a (spin b)).symm.trans (h a b))

theorem symmetry (f : first R) (h : like R) (a b : Signs) :
    R (b,a) = R (a,b) := by
  have step (m : ℕ) (z : Signs) : R (spin^[m] base,z) = R (base,spin^[m] z) := by
    induction m generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',f,ih,Function.iterate_succ_apply',other f h]
  have k (x y : Signs) : R (x,y) = R (base,advance x y) := by
    have v := step (Six335.count x) y
    rw [Feed335.place] at v
    exact v
  have t (z : Signs) : advance z base = z := Feed335.place z
  rw [k b a,k a b]
  have e : advance b a = advance a b := by
    have v := commute a b base
    rwa [t a,t b] at v
  rw [e]

theorem pinned (f : first R) (h : like R) : carries R one base ∧ live R := by
  refine ⟨⟨other f h,symmetry f h⟩,?_⟩
  have v : R (base,Cycle326.two) = spin (spin (R (base,base))) :=
    (other f h base one).trans (congrArg spin (other f h base base))
  exact fun j => (by decide : Cycle326.two ≠ base)
    ((cancelOffset Cycle326.two base (R (base,base))).mp (v.symm.trans j))

theorem iff235 (f : first R) : like R ↔ cov R := by
  refine ⟨fun h => ⟨one,base,(pinned f h).1⟩,?_⟩
  rintro ⟨d,e,k⟩ a b
  rw [f,← (memberMove k).2.2 a b,f]

theorem withoutFirst :
    like shiftedRow ∧ live shiftedRow ∧ ¬ cov shiftedRow := by
  refine ⟨?_,by unfold live; decide,?_⟩
  · intro a b
    rcases a with ⟨i,j⟩
    rcases b with ⟨k,l⟩
    cases i <;> cases j <;> cases k <;> cases l <;> decide
  · rintro ⟨d,e,k⟩
    exact (by decide : shiftedRow (one,base) ≠ shiftedRow (base,one))
      ((memberMove k).2.2 base base)

end Seeker.Audit238
