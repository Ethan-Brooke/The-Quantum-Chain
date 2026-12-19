/-
APF Foundation Ledger — private research, Seeker 297
name: APFSeeker_a_physical_reader_of_the_later_profile_cannot_extract_opposite_answers
title: A physical reader of the later profile cannot extract opposite answers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295, 296 and master c9a3405e.
statement: A physical reader of the later profile cannot extract opposite answers. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_later_policy_and_every_budget_read_the_same_answers_after_value_agreement

set_option autoImplicit false

namespace Seeker.Return297

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)
open Seeker.Fold296
open APFOne.ReturnTest
open APFOne.FieldContinuation (terminal Tree answer)

variable {x y : Room} {g : Ctx} {u : Word Fr gTwo g} {p q : St g}

theorem sameClass (h : stillAlike x y) (l : Executes step u x p) (r : Executes step u y q)
    (D : NNReal) :
    APFB01.physicalClass (InClass D g) p = APFB01.physicalClass (InClass D g) q :=
  Quot.sound (((h u).2 p q l r).2.1 D)

theorem noReader (h : stillAlike x y) (ne : insideAnswer x ≠ insideAnswer y)
    (l : Executes step u x p) (r : Executes step u y q)
    (D : NNReal) (read : APFB01.PhysicalState (InClass D g) → Bool) :
    ¬ (read (APFB01.physicalClass (InClass D g) p) = insideAnswer x ∧
       read (APFB01.physicalClass (InClass D g) q) = insideAnswer y) := by
  rintro ⟨a,b⟩
  exact ne (a.symm.trans ((congrArg read (sameClass h l r D)).trans b))

/-- This is a criterion on two supplied auxiliary values. It grants no access
    to a different input, and it is not a procedure for obtaining either value. -/
theorem extraData {A : Type} (h : stillAlike x y) (ne : insideAnswer x ≠ insideAnswer y)
    (l : Executes step u x p) (r : Executes step u y q)
    (D : NNReal) (i j : A) :
    (∃ f : A → APFB01.PhysicalState (InClass D g) → Bool,
      f i (APFB01.physicalClass (InClass D g) p) = insideAnswer x ∧
      f j (APFB01.physicalClass (InClass D g) q) = insideAnswer y) ↔ i ≠ j := by
  classical
  constructor
  · rintro ⟨f,a,b⟩ rfl
    exact noReader h ne l r D (f _) ⟨a,b⟩
  · intro e
    refine ⟨fun k _ => if k = i then insideAnswer x else insideAnswer y,?_,?_⟩
    · exact if_pos rfl
    · exact if_neg (Ne.symm e)

theorem noAdaptive (h : stillAlike x y) (ne : insideAnswer x ≠ insideAnswer y)
    (t : Tree Bool gTwo) :
    ¬ (answer t x = insideAnswer x ∧ answer t y = insideAnswer y) := by
  rintro ⟨a,b⟩
  have c := ((h (.nil gTwo)).2 x y rfl rfl).2.2 Bool t
  exact ne (a.symm.trans (c.trans b))

end Seeker.Return297
