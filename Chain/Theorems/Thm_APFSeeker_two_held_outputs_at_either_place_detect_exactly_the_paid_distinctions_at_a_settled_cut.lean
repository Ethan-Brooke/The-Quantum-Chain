/-
APF Foundation Ledger — private research, Seeker 304
name: APFSeeker_two_held_outputs_at_either_place_detect_exactly_the_paid_distinctions_at_a_settled_cut
title: The held outputs test precisely what survives at the two settled endpoints
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, R115 and master 215307ec.
statement: At settled ends with lit listed forms and a fixed field and book, joint separation of the two pairs of signs is equivalent to distinct paid profiles.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_on_the_original_fixed_field_no_lost_alternative_is_equivalent_to_one_physical_return_for_the_whole_family

set_option autoImplicit false

namespace Seeker.Return304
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

variable {C : NNReal} {n : Fin 4}

theorem fromHome {b : Bool} (hr : Respects C) (h : HeldGrid138.OriginalRun C hr b 0)
    (j : Nat) : ∀ i, held (context89 (reached 0 j home).2 i) := by
  induction j with
  | zero =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,startHeld,_⟩ := h
    exact startHeld
  | succ j ih =>
    rw [reached]
    exact Knock132.heldAfter 0 _ ih

theorem originalCuts (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (origin : HeldGrid138.OriginalRun C hr b 0) (k m : Nat) (hk : 2 ≤ k) :
    let x := fun v => stopped n v k m
    let p := fun v => historyTo n v k m
    SignInputs.listed (x true) = SignInputs.listed (x false) ∧
    (∀ v, Complete C hr b (p v) (x v) ∧ litAt (x v) ∧
      (∀ i, held (context89 (x v).2 i)) ∧
      signsAt false (x v) = v ∧ signsAt true (x v) = !v ∧
      (x v).1 = (reached 0 n.val home).1) ∧
    Function.Injective (fun v => InClass C gTwo (x v)) := by
  intro x p
  refine ⟨sameList hc hr b h k m,?_,Bool.injective_iff.mpr
    (Ne.symm (initialSeparation hc hr b h k m hk))⟩
  intro v
  obtain ⟨_,_,d,l,_,held0,_,_,s,t,g,_,r⟩ := capture hc hr b h v k m hk
  refine ⟨d,l,?_,(Timed150.rawGate 0 3 (x v)).symm.trans s,
    (Timed150.rawGate 0 7 (x v)).symm.trans t,g⟩
  intro i
  fin_cases i
  · exact held0
  · change held (context89 (stopped n v k m).2 1)
    rw [r]
    exact fromHome hr origin n.val 1

theorem atSettled {hr : Respects C} {b : Bool} {p q : LocalWord} {x y : Room}
    (d : Complete C hr b p x) (e : Complete C hr b q y)
    (g : x.1 = y.1) (lx : litAt x) (ly : litAt y)
    (a : ∀ i, held (context89 x.2 i)) (b' : ∀ i, held (context89 y.2 i)) :
    InClass C gTwo x ≠ InClass C gTwo y ↔
      ∃ i : Fin 2, ∃ j : Fin 8, (j = 3 ∨ j = 7) ∧
        (context89 x.2 i).2 j ≠ (context89 y.2 i).2 j := by
  have eq := (observableBits d e g lx ly).1
  constructor
  · intro diff
    by_contra h
    have same (i : Fin 2) (j : Fin 8) (hj : j = 3 ∨ j = 7) :
        (context89 x.2 i).2 j = (context89 y.2 i).2 j :=
      Classical.byContradiction fun no => h ⟨i,j,hj,no⟩
    apply diff
    apply eq.mpr
    exact funext (Profile186.cells x y fun i =>
      heldExt _ _ (b' i) (a i) (same i 3 (.inl rfl)) (same i 7 (.inr rfl)))
  · rintro ⟨i,j,_,diff⟩ id
    apply diff
    rw [← Timed150.rawGate i j x,← Timed150.rawGate i j y]
    exact congrFun (eq.mp id) _

end Seeker.Return304
