/-
APF Foundation Ledger — private research, Seeker 304
name: APFSeeker_the_two_original_signs_reenter_through_a_profile_involution_without_a_raw_reverse
title: Re-entry and exact paid return with no literal inverse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, R115 and master 215307ec.
statement: The wrapped exchange crosses both output signs on every iteration starting at settlement. All iterations execute at the original price, preserving the tasks read by the actual keys. Two repetitions restore every paid future.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_an_exchange_with_two_extra_crossings_preserves_all_profile_distinctions_but_lacks_a_raw_inverse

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

theorem oneVisit (x : Room) (h : held (context89 x.2 0)) :
    held (context89 (turn x).2 0) ∧
      ∀ j, signsAt j (turn x) = !signsAt j x := by
  have d := (turnMatch x).2.2.2.1
  constructor
  · rw [d]
    exact (settledPair false x h).1
  intro j
  have eq : context89 (turn x).2 0 = context89 (advance true x).2 0 := by
    obtain ⟨i,f⟩ := (heldPhase _).mp h
    rw [d,(effects false x).2.2.2.2,(effects true x).2.2.2.2,f,Reentry303.half,Reentry303.half]
  unfold signsAt
  rw [eq]
  exact crosses j x

theorem iterations (x : Room) (t : Nat) :
    charge (visits t) = ∅ ∧ Executes step (visits t) x (turn^[t] x) ∧
    (turn^[t] x).1 = x.1 ∧ (turn^[t] x).2.1 = x.2.1 ∧
    context89 (turn^[t] x).2 1 = context89 x.2 1 ∧
    (held (context89 x.2 0) → held (context89 (turn^[t] x).2 0)) := by
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl,id⟩
  | succ t ih =>
    obtain ⟨cost,go,g,l,r,s⟩ := ih
    obtain ⟨g',l',_,_,r'⟩ := turnMatch (turn^[t] x)
    rw [visits,Function.iterate_succ_apply',charge_append,cost,turnCost,Finset.union_empty]
    exact ⟨rfl,(executes_append step _ _ _ _).mpr ⟨_,go,runOne wrapped _⟩,
      g'.trans g,l'.trans l,r'.trans r,fun h => (oneVisit _ (s h)).1⟩

theorem manyPaid {hr : Respects C} {b : Bool} {p : LocalWord} {x : Room}
    (d : Complete C hr b p x) (lit : litAt x) (t : Nat) :
    Complete C hr b (p.append (visits t)) (turn^[t] x) := by
  obtain ⟨fee,go,g,l,_⟩ := iterations x t
  exact Time185.addRun C hr b _ _ _ _ d go (by rw [fee]; exact Finset.empty_subset _)
    (Series150.keepsTask C hr _ _ g (by rw [l]; exact lit) d.2.2.1)

theorem reentersHere {hr : Respects C} {b : Bool} {p : LocalWord} {x : Room}
    (d : Complete C hr b p x) (settled : held (context89 x.2 0)) (j : Bool) :
    HeldOnD signsAt
      (fun r y => ∀ t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo),
        Reads gTwo r (Retarget.tasks C hr gTwo t).val →
        t.val (APFB01.physicalClass (InClass C gTwo) y) =
        t.val (APFB01.physicalClass (InClass C gTwo) x))
      keys turn j x := by
  constructor
  · intro k r mem t seen
    obtain ⟨cost,go,_⟩ := iterations x k
    exact afterPrior C hr p _ d.1 cost go t ⟨r,by rw [d.2.2.2.1]; exact mem,seen⟩
  · intro k
    have settledNow := (iterations x k).2.2.2.2.2 settled
    change signsAt j (turn^[k+1] x) = value (Form.cross (normal (signsAt j (turn^[k] x))))
    rw [Function.iterate_succ_apply',(oneVisit _ settledNow).2]
    cases signsAt j (turn^[k] x) <;> rfl

/-- Replacing the exchange under any common continuation is undetectable.
This is a statement about the specified continuation grammar. -/
theorem underSuffix (x : Room) :
    Return297.stillAlike (turn x) (advance false x) :=
  Return297.stable (turnMatch x).2.2.1

theorem noHold304 (C : NNReal) {ι D : Type*} (reads : D → Room → Bool) (dist : ι → D)
    (G : ι → ι → ℝ) (sigma : Equiv.Perm ι) (flip : ι → Bool) :
    ¬ IsHoldWord (Record := Rec) (Raw := St) (InClass C)
        (fun g w j => j ∈ resource g w) step (instruction wrapped) reads dist G sigma flip := by
  rintro ⟨_,_,w,cancel⟩
  exact neverRaw C w cancel

end Seeker.Return304
