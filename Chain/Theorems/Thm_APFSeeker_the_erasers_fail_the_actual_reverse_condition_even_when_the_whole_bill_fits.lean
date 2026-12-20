/-
APF Foundation Ledger — private research, Seeker 302
name: APFSeeker_the_erasers_fail_the_actual_reverse_condition_even_when_the_whole_bill_fits
title: A recovery can fail to have an inverse
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 301.
statement: Either eraser fails even a common undo on the two reached inputs. The original word and the word with no kept address both fail the typed hold condition.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_distinct_held_answers_recover_to_one_profile_without_keeping_a_record

set_option autoImplicit false

namespace Seeker.Recovery302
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

variable {C : NNReal} {n : Fin 4}

theorem initialSeparation (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) :
    InClass C gTwo (stopped n true k m) ≠ InClass C gTwo (stopped n false k m) := by
  obtain ⟨F,bit,_⟩ := savedBit hc hr b h k m hk
  intro same
  have eq : APFB01.physicalClass (InClass C gTwo) (stopped n true k m) =
      APFB01.physicalClass (InClass C gTwo) (stopped n false k m) := Quot.sound same
  exact Bool.false_ne_true ((bit false).symm.trans ((congrArg F eq.symm).trans (bit true)))

theorem noCommonUndo {x y : Bool → Room} {ref : Room}
    (sep : InClass C gTwo (x true) ≠ InClass C gTwo (x false))
    (same : ∀ v, agrees (y v) ref) (q : LocalWord) :
    ¬ ∃ z : Bool → Room, ∀ v, Executes step q (y v) (z v) ∧
      InClass C gTwo (z v) = InClass C gTwo (x v) := by
  rintro ⟨z,both⟩
  obtain ⟨r,readyRef⟩ := ((Return297.stable (same true)) q).1.mp ⟨_,(both true).1⟩
  have eq (v : Bool) : InClass C gTwo (x v) = InClass C gTwo r :=
    (both v).2.symm.trans
      ((((Return297.stable (same v)) q).2 _ _ (both v).1 readyRef).2.1 C)
  exact sep ((eq true).trans (eq false).symm)

theorem noInverse {x y : Bool → Room} {ref : Room} {p : LocalWord}
    (sep : InClass C gTwo (x true) ≠ InClass C gTwo (x false))
    (same : ∀ v, agrees (y v) ref) (go : ∀ v, Executes step p (x v) (y v))
    (q : LocalWord) :
    ¬ IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w k => k ∈ resource g w) step p q := by
  rintro ⟨_,_,f,g,run,back,inv,_⟩
  apply noCommonUndo sep same q
  refine ⟨x,fun v => ⟨?_,rfl⟩⟩
  apply (back _ _).mpr
  rw [(run _ _).mp (go v)]
  exact (inv _).symm

theorem oldRun (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) (v : Bool) :
    let x := stopped n v k m
    Executes step (commands erase301) x (result x erase301) := by
  obtain ⟨_,_,_,_,p,_,_,_,_,_,_,_,_⟩ := capture hc hr b h v k m hk
  have low : context89 (stopped n v k m).2 0 = (false,eight (pole v)) := by
    rw [show context89 (stopped n v k m).2 0 = fieldAt (pole v) from p]
    exact Prod.ext (signs v).2.1 rfl
  exact (Origin188.along erase301 _ _ low).1

theorem neitherReverse (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) (q : LocalWord) :
    (¬ IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w j => j ∈ resource g w) step (commands erase301) q) ∧
    (¬ IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w j => j ∈ resource g w) step (word recover) q) := by
  have sep := initialSeparation hc hr b h k m hk
  constructor
  · exact noInverse (x := fun v => stopped n v k m)
      (y := fun v => result (stopped n v k m) erase301) sep
      (fun v => (Latch301.reset hc hr b h v k m hk).2.2) (oldRun hc hr b h k m hk) q
  · exact noInverse (x := fun v => stopped n v k m)
      (y := fun v => stateAt (stopped n v k m) recover) sep
      (fun v => (settledReturn hc hr b h k m hk v).2.2.2.2.2)
      (fun v => (travel (stopped n v k m) recover).1) q

theorem neitherHold (hc : 1 ≤ C) {ι D : Type*} (reads : D → Room → Bool) (dist : ι → D)
    (G : ι → ι → ℝ) (sigma : Equiv.Perm ι) (flip : ι → Bool) :
    (¬ IsHoldWord (Record := Rec) (Raw := St) (InClass C)
      (fun g w j => j ∈ resource g w) step (commands erase301) reads dist G sigma flip) ∧
    (¬ IsHoldWord (Record := Rec) (Raw := St) (InClass C)
      (fun g w j => j ∈ resource g w) step (word recover) reads dist G sigma flip) := by
  let hr : Respects C := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨n,h,_⟩ := Timing299.start C hc hr
  constructor
  · exact fun hold => oldNotFree hold.2.1
  · rintro ⟨_,_,q,rev⟩
    exact (neitherReverse hc hr false h 2 0 (by decide) q).2 rev

end Seeker.Recovery302
