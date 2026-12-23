/-
name: APFVoid_from_either_original_launch_and_every_sign_setting_one_paid_question_after_the_keeper_tells_whether_anything_is_left
title: From either original launch and every sign setting, one paid question after the keeper tells whether anything is left
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what cancels against the same reference on the original joint, Closet b0728de5e, void/cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. indicated, computed: a fixed wire marks whether any entry is left, and the word is run and paid.
 2. paidCancellation: after the registered keeper one question tells the two sums apart by it, for three epsilon in all.
 3. named: this from either original launch, at each of the sixteen sign settings.
note: Void: nought at a port does not forbid keeping a record of it. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWireThatMarksWhetherAnythingIsLeftAndItsWord
import Theorems.Thm_APFVoid_against_the_same_opposing_reference_the_repeated_sum_leaves_nothing_and_the_mixed_sum_leaves_a_rest_of_squared_size_eight
import Definitions.Def_APFVoid_TheWireThatMakesTheOpposingReferenceTheWireThatAddsAndWhatIsLeft

set_option autoImplicit false

namespace Astra.Cancel316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Sheet222 Seeker.Knock132

open Seeker.Meet317

open APFSib.JointSheets APFSib.TwoSums

open Astra.SumKeeper316

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open Seeker.Source241 (initial)

open Astra.Launch316

-- Preserve the residual entries and store positive answers to both questions.

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem indicated (p : paid C hr x w s) (o d : Bool) :
    lit (outputRoom o s) d = true ↔ d=o := by
  have ar := (arithmetic o s p.2.2.1.2.2).2.2.1
  have z : port (result o s) false = 0 ↔ o=false := by
    rw [ar]
    cases o
    · simp [residual,turned]
    · have h := size true s
      constructor
      · intro e
        rw [e] at h
        contradiction
      · simp
  have e : see (result o s) (anyHere 0) = false ↔ o=false :=
    (noSignal (result o s) false).trans z
  cases d
  · change (!see (result o s) (anyHere 0)) = true ↔ false=o
    simpa only [Bool.not_eq_true',eq_comm (a := false) (b := o)] using e
  · change see (result o s) (anyHere 0) = true ↔ true=o
    cases h : see (result o s) (anyHere 0) <;> cases o <;> simp_all

theorem computed (p : paid C hr x w s) (o : Bool) :
    Seeker.Persistence307.paid C hr x (outputWord w o) (outputRoom o s) :=
  applyWire (applyWire (applyWire (make p o) balance (fun _ => rfl)) addWire (fun _ => rfl))
    checkZero (fun _ => rfl)

-- Read only after executing the original keeper. No branch input reaches the reader.

theorem paidCancellation (p : paid C hr x w s) (book : booked s) (o : Bool) :
    let v := (outputWord w o).append keeper
    let t := ServingMotion.finish (outputRoom o s)
    (∀ d, InClass C gTwo x ⟨gTwo,v.append (read d)⟩ ↔ d=o) ∧
    Seeker.Persistence307.paid C hr x (v.append (read o)) (seen o t) ∧
    ∀ ε, Seeker.Price086.bill86 ε (v.append (read o))=3*ε := by
  intro v t
  have q := computed p o
  obtain ⟨k,agree,_⟩ := preserve q (fun _ => rfl) book
  have report (d : Bool) : lit t d = true ↔ d=o := by
    have same : lit (outputRoom o s) d = lit t d := agree.2.2 (index d)
    rw [← same]
    exact indicated p o d
  have done := (askFlag k o).2 ((report o).mpr rfl)
  exact ⟨fun d => ((askFlag k d).1).trans (report d),done,done.2.2.2.2.1⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := initial (realInput side)
    ∀ u v : Signs, ∃ (w : Local) (s : Room), paid C hr x w s ∧ signAt s 0=u ∧ signAt s 1=v ∧
      ∀ o, let history := ((outputWord w o).append keeper)
        let t := ServingMotion.finish (outputRoom o s)
        (∀ d, InClass C gTwo x ⟨gTwo,history.append (read d)⟩ ↔ d=o) ∧
        Seeker.Persistence307.paid C hr x (history.append (read o)) (seen o t) ∧
        ∀ ε, Seeker.Price086.bill86 ε (history.append (read o))=3*ε := by
  intro x u v
  let a : ℤ := if side then -1 else 1
  have start := (launch C hc hr a 0 (-a) 0).2
  obtain ⟨w,s,p,g,l,r,_⟩ := sixteen start u v
  have book : booked s := by unfold booked; rw [g]; exact originalBook
  exact ⟨w,s,p,l,r,paidCancellation p book⟩

end Astra.Cancel316
