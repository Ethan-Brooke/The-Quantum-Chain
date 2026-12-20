/-
APF Foundation Ledger — private research, Seeker 297
name: APFSeeker_no_admitted_later_interaction_recovers_the_sign_or_restores_both_earlier_profiles
title: No admitted later interaction recovers the sign or restores both earlier profiles
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295, 296 and master c9a3405e.
statement: No admitted later interaction recovers the sign or restores both earlier profiles. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_physical_reader_of_the_later_profile_cannot_extract_opposite_answers
import Theorems.Thm_APFSeeker_the_two_actual_histories_preserve_their_joint_task_while_hiding_a_decodable_sign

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem sealedPair (h : served C hr b w s a) (n : ℕ) :
    stillAlike (cut s n true) (cut s n false) :=
  stable (agreeCut h n)

theorem excluded (h : served C hr b w s a) (n : ℕ) (t : Tree Bool gTwo) :
    ¬ ∀ k, answer t (cut s n k) = Switch295.indicator (afterTwo a k) := by
  intro e
  apply noAdaptive (sealedPair h n) (unlike h n) t
  exact ⟨(e true).trans (acrossAll h n true).2.symm,
    (e false).trans (acrossAll h n false).2.symm⟩

theorem noBack (h : served C hr b w s a) (n : ℕ) (u : LocalWord) :
    ¬ ∀ k, ∃ z, Executes step u (cut s n k) z ∧
      Return.cls C z = Return.cls C (arrived s n k) := by
  intro e
  obtain ⟨p,l,f⟩ := e true
  obtain ⟨q,r,g⟩ := e false
  exact earlierDifferent h n (f.symm.trans ((sameClass (sealedPair h n) l r C).trans g))

theorem through (h : served C hr b w s a) (n : ℕ) {g : Ctx} (u : Word Fr gTwo g)
    (ok : InClass C gTwo (launch b) ⟨g,(history w n true).append u⟩) :
    InClass C gTwo (launch b) ⟨g,(history w n false).append u⟩ ∧
    calibration gTwo (keys ∪ charge u) ≤ cap C gTwo ∧
    ∃ p q, Executes step u (cut s n true) p ∧ Executes step u (cut s n false) q ∧
      agrees p q ∧ (∀ (A : Type) (t : Tree A g), answer t p = answer t q) ∧
      ∀ D : NNReal, ∀ f : APFB01.PhysicalState (InClass D g) → Bool,
        ¬ (f (APFB01.physicalClass (InClass D g) p) = insideAnswer (cut s n true) ∧
           f (APFB01.physicalClass (InClass D g) q) = insideAnswer (cut s n false)) := by
  have j := (bothTasks h n).1
  have adm := (j.2.2.2.2 ⟨g,u⟩).mp ok
  obtain ⟨⟨p,l⟩,bound⟩ := (j.1.2.2.2.2.2 u).mp ok
  obtain ⟨⟨q,r⟩,_⟩ := (j.2.1.2.2.2.2.2 u).mp adm
  have z := (sealedPair h n u).2 p q l r
  exact ⟨adm,bound,p,q,l,r,z.1,z.2.2,noReader (sealedPair h n) (unlike h n) l r⟩

end Seeker.Return297
