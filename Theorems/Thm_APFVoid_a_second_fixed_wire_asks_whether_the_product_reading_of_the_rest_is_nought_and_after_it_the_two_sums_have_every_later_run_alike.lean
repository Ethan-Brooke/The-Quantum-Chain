/-
name: APFVoid_a_second_fixed_wire_asks_whether_the_product_reading_of_the_rest_is_nought_and_after_it_the_two_sums_have_every_later_run_alike
title: A second fixed wire asks whether the product reading of the rest is nought, and after it the two sums have every later run alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what cancels against the same reference on the original joint, Closet b0728de5e, void/cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. compares, headingTest: a fixed form on the marks is drawn exactly when the product reading of the port is nought.
 2. projected: the wire that keeps that one answer is run and paid for both sums, the answer is read back for three epsilon, and every later word is
    allowed for one exactly when it is for the other.
note: Void: so two receivers of the same price test nought in two ways on one rest. The choice between them is not made here. The builder: one step of the proof of projected is taken in two, to build under 4 GB; the statement is as filed. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheFormThatIsDrawnWhenTheProductReadingIsNoughtAndTheWireThatKeepsThatAnswer
import Theorems.Thm_APFVoid_from_either_original_launch_and_every_sign_setting_one_paid_question_after_the_keeper_tells_whether_anything_is_left
import Definitions.Def_APFVoid_TheWireThatMarksWhetherAnythingIsLeftAndItsWord

set_option autoImplicit false

namespace Astra.Cancel316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Meet317

open Seeker.Test231 (allOf)

open Seeker.Self232 Seeker.Keep233 Seeker.Sheet222 Seeker.Knock132

open APFSib.JointSheets

open Astra.SumKeeper316

-- Compare signed entries, including either zero encoding.

theorem compares (s : Room) (opposite : Bool) (i j k l : Fin 2) :
    see s (compareAt opposite i j k l) = true ↔
      port s false i j = (if opposite then -port s false k l else port s false k l) := by
  cases opposite <;>
    simp only [compareAt,both,eqSignBit,signedTap,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      if_false,if_true,invert,port,show (0:ℕ)+1=1 from rfl] <;>
    cases see s (tap 0 i j) <;> cases see s (tap 1 i j) <;>
    cases see s (tap 0 k l) <;> cases see s (tap 1 k l) <;> decide

theorem headingTest (s : Room) :
    see s zeroHeading = true ↔ productReading (port s false) = 0 := by
  simp only [zeroHeading,both,Bool.and_eq_true,compares,Bool.false_eq_true,if_false,if_true,
    Zsqrtd.ext_iff,productReading,Zsqrtd.re_zero,Zsqrtd.im_zero]
  omega

-- Record only this one exact answer, on both branches with one fixed wire.

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem projected (p : paid C hr x w s) :
    (∀ o, let v := headingHistory w o
      Seeker.Persistence307.paid C hr x (v.append (read false)) (seen false (byHeading o s)) ∧
      ∀ ε, Seeker.Price086.bill86 ε (v.append (read false)) = 3*ε) ∧
    (∀ {k : Ctx} (u : Word Fr gTwo k), InClass C gTwo x ⟨k,(headingHistory w false).append u⟩ ↔
      InClass C gTwo x ⟨k,(headingHistory w true).append u⟩) := by
  have run (o : Bool) : Seeker.Persistence307.paid C hr x (headingHistory w o) (byHeading o s) :=
    applyWire (applyWire (applyWire (make p o) balance (fun _ => rfl)) addWire (fun _ => rfl))
      zeroRecorder (fun _ => rfl)
  have hit (o : Bool) : see (result o s) zeroHeading = true := by
    apply (headingTest _).mpr
    rw [(arithmetic o s p.2.2.1.2.2).2.2.1,productZero]
  constructor
  · intro o v
    have paidRead := (askFlag (run o) false).2 (hit o)
    exact ⟨paidRead,paidRead.2.2.2.2.1⟩
  · intro k u
    have grid (o : Bool) : (byHeading o s).1 = s.1 := rfl
    have own (o : Bool) : drawn (byHeading o s) := fun _ => rfl
    have agree : ReturnTest.agrees (byHeading false s) (byHeading true s) :=
      ⟨(grid false).trans (grid true).symm,fun j => (own false j).trans (own true j).symm,
        fun _ => (hit false).trans (hit true).symm⟩
    rw [(run false).2.2.2.2.2 u,(run true).2.2.2.2.2 u]
    exact and_congr (Seeker.Return297.moves u agree).2 Iff.rfl

end Astra.Cancel316
