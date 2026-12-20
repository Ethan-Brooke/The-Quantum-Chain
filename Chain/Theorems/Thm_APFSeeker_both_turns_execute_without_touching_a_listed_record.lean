/-
APF Foundation Ledger — private research, Seeker 303
name: APFSeeker_both_turns_execute_without_touching_a_listed_record
title: The two native steps are executable and keep no keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, master 9b4beede and Seeker 302.
statement: Both steps execute unconditionally, preserve the other ring and leave both listed forms, grid and book alone. Their exact first-ring actions are computed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TwoTurnsOfTheOriginalMarks

set_option autoImplicit false

namespace Seeker.Reentry303
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

open Seeker.Recovery302
open APFSib.Basement (HeldOnD ReEnters)
open APFMark.Inside (runWire)

variable {C : NNReal} {n : Fin 4}

theorem free (d : Bool) : charge (once d) = ∅ := by
  have h : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators (wiring d)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨z,hz⟩ := (APFMark.Words.what_a_wire_keeps _ _ i).mp hi
    cases d <;> fin_cases i <;> exact absurd rfl hz
  change (APFMark.Words.keptFrag _ _ _ (.wire _ (wiring d))).map (inrE gTwo) ∪ ∅ = ∅
  rw [h, Finset.map_empty, Finset.union_empty]

theorem effects (d : Bool) (s : Room) :
    let y := advance d s
    Executes step (once d) s y ∧ y.1 = s.1 ∧ y.2.1 = s.2.1 ∧
    context89 y.2 1 = context89 s.2 1 ∧
    context89 y.2 0 = image d (context89 s.2 0) := by
  refine ⟨⟨advance d s,⟨trivial,rfl⟩,rfl⟩,rfl,?_,?_,?_⟩
  · funext i
    cases d <;> fin_cases i <;> rfl
  · cases d <;> exact Prod.ext rfl (funext (by intro i; fin_cases i <;> rfl))
  · cases d <;> exact Prod.ext rfl (funext (by intro i; fin_cases i <;> rfl))

theorem reverseRaw (s : Room) : advance false (advance false s) = s := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem meetings (d : Bool) (k : Nat) (s : Room) :
    charge (times d k) = ∅ ∧ Executes step (times d k) s ((advance d)^[k] s) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [times, Function.iterate_succ_apply', charge_append, ih.1, free, Finset.union_empty]
    exact ⟨rfl,(executes_append step _ _ _ _).mpr ⟨_,ih.2,(effects d _).1⟩⟩

theorem paid (hr : Respects C) (b : Bool) (w : LocalWord) (s : Room)
    (done : Complete C hr b w s) (lit : ∀ i, value (s.2.1 i) = true)
    (d : Bool) (k : Nat) :
    let y := (advance d)^[k] s
    Complete C hr b (w.append (times d k)) y ∧
    y.1 = s.1 ∧ y.2.1 = s.2.1 ∧ context89 y.2 1 = context89 s.2 1 := by
  have stay (j : Nat) :
      let t := (advance d)^[j] s
      t.1 = s.1 ∧ t.2.1 = s.2.1 ∧ context89 t.2 1 = context89 s.2 1 := by
    induction j with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨_,g,l,r,_⟩ := effects d ((advance d)^[j] s)
      exact ⟨g.trans ih.1,l.trans ih.2.1,r.trans ih.2.2⟩
  obtain ⟨fee,run⟩ := meetings d k s
  have h := stay k
  exact ⟨Time185.addRun C hr b _ _ _ _ done run (by rw [fee]; exact Finset.empty_subset _)
    (Series150.keepsTask C hr _ _ h.1 (by rw [h.2.1]; exact lit) done.2.2.1),h⟩

end Seeker.Reentry303
