/-
APF Foundation Ledger — private research, Seeker 305
name: APFSeeker_the_same_two_holds_reproduce_both_ends_of_every_paid_history_in_the_family
title: Two original holds reproduce both ends of every history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, B01, B06, R115, R193, Sib 610, master 215307ec and Seeker 304.
statement: Fit all physical classes at fixed grid and book with both places drawn. Each native direction acts on the corresponding actual endpoints and preserves every further paid test.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_single_permutation_fits_all_histories_exactly_when_their_identifications_agree

set_option autoImplicit false

namespace Seeker.Physical305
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

open Seeker.Reentry303

open Seeker.Return304
open APFPaper5.K2 (ExecutesAs)

variable {C : NNReal}


variable {I : Type} {hr : Respects C} {b : Bool} {p q : I → LocalWord} {x y : I → Room}

theorem fitOne {s t : Room} {a d : LocalWord}
    (src : Complete C hr b a s) (dst : Complete C hr b d t)
    (ls : litAt s) (lt : litAt t) (frame : t.1 = s.1)
    (e : Fin 18 → Expr) (matchBitsAt : (fun j => readExpr s (e j)) = bits t) :
    restored C hr b d (a.append (instruction (guarded e))) t (push (guarded e) s) := by
  have f := leftAlone e s
  have l : litAt (push (guarded e) s) := by
    unfold litAt
    rw [f.2]
    exact ls
  exact restoreAt dst (paidWire src ls (emptyKeys e) f)
    (litAgree (f.1.trans frame.symm) l lt ((tableOn e s ls).trans matchBitsAt))

theorem bothWays (d : ∀ i, Complete C hr b (p i) (x i))
    (e : ∀ i, Complete C hr b (q i) (y i))
    (fixed : ∀ i j, (x i).1 = (x j).1)
    (litX : ∀ i, litAt (x i)) (litY : ∀ i, litAt (y i))
    (frame : ∀ i, (y i).1 = (x i).1) :
    (∀ i j, InClass C gTwo (x i) = InClass C gTwo (x j) ↔
      InClass C gTwo (y i) = InClass C gTwo (y j)) ↔ pairFor hr b p q x y := by
  refine ⟨fun same => ?_,pairOnlyIf⟩
  have eq (i j : I) := (frame i).trans ((fixed i j).trans (frame j).symm)
  have table (i j : I) : bits (x i) = bits (x j) ↔ bits (y i) = bits (y j) :=
    (observableBits (d i) (d j) (fixed i j) (litX i) (litX j)).1.symm.trans
      ((same i j).trans (observableBits (e i) (e j) (eq i j) (litY i) (litY j)).1)
  obtain ⟨f,law⟩ := extendTable _ _ table
  obtain ⟨a,ha⟩ := represent f
  obtain ⟨c,hc⟩ := represent f.symm
  have go := undoValues f a c ha hc
  have back := undoValues f.symm c a hc ha
  obtain ⟨left,right,holdA,holdC⟩ := bothHolds hr (emptyKeys a) (emptyKeys c) go back
  refine ⟨guarded a,guarded c,emptyKeys a,emptyKeys c,left,right,holdA,holdC,
    fun r => ⟨go r,back r⟩,?_⟩
  intro i
  exact ⟨⟨runOne _ _,fitOne (d i) (e i) (litX i) (litY i) (frame i) a
    ((funext (ha (x i))).trans (law i))⟩,
    ⟨runOne _ _,fitOne (e i) (d i) (litY i) (litX i) (frame i).symm c
      ((funext (hc (y i))).trans (f.symm_apply_eq.mpr (law i).symm))⟩⟩

end Seeker.Physical305
