/-
APF Foundation Ledger — private research, Seeker 302
name: APFSeeker_the_existing_keeper_question_and_the_stored_output_separate_at_a_held_cut
title: What a keeper can see on the held ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 301.
statement: Every further knock sequence preserves agreement of the input on these two readings. Even the empty test on the third indexed gate sees a change. A fixed map commuting with the knock cannot implement the two assignments.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_no_earlier_record_can_separate_the_two_held_starts_under_the_original_persistence_rule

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

open APFPaper5.K1.SideAndRing (pert)

theorem inputRuns (x y : Reading) (same : x.1 = y.1) :
    ToldApartByNoRun pert Prod.fst y x := by
  intro ts
  induction ts with
  | nil => exact fun _ => same.symm
  | cons t ts ih =>
    intro allIn
    have tEq : t = APFPaper5.K1.SideAndRing.knock := allIn t (by simp)
    subst t
    have tail := ih (fun r hr => allIn r (List.mem_cons_of_mem _ hr))
    exact congrArg Bool.not tail

theorem signChanged {x y : Reading} (diff : y.2 3 ≠ x.2 3) :
    ¬ ToldApartByNoRun pert (fun z => z.2 3) y x := by
  intro no
  exact diff (no [] (by simp))

theorem questions (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) :
    let x := stopped n false k m
    let y := result x erase301
    let a := context89 x.2 0
    let z := context89 y.2 0
    Complete C hr b ((historyTo n false k m).append (commands erase301)) y ∧
    held a ∧ held z ∧ rawSide x = false ∧ rawSide y = true ∧
    ToldApartByNoRun pert Prod.fst z a ∧
    ¬ ToldApartByNoRun pert (fun r => r.2 3) z a := by
  intro x y a z
  obtain ⟨_,_,_,_,p,hx,i,_⟩ := capture hc hr b h false k m hk
  obtain ⟨d,_,e,_⟩ := disturbed hc hr b h k m hk false erase301
  have start : a = fieldAt 2 := p
  have finish : z = fieldAt 0 := e.trans (Prod.ext rfl (mergedCode false).2)
  have lo : a.2 3 = false := (congrFun (congrArg Prod.snd start) 3).trans rfl
  have hi : z.2 3 = true := (congrFun (congrArg Prod.snd finish) 3).trans rfl
  refine ⟨d,hx,(Latch301.reset hc hr b h false k m hk).2.1,lo,hi,inputRuns a z ?_,
    signChanged ?_⟩
  · rw [start,finish]
    rfl
  · rw [lo,hi]
    decide

/-- A requirement for a keeper of this particular output. The variable
after is the actual response on the specified case. No assumption that
every perturbation has been assigned this output to keep. -/
theorem notItsKeeper {P : Type*} (after : P → (Reading → Reading) → Reading → Reading)
    (p : P) (e : after p APFPaper5.K1.SideAndRing.knock (fieldAt 2) = fieldAt 0) :
    ¬ PutsBackAsFarAsRunsCanTell pert held (fun r => r.2 3) after p := by
  intro puts
  have init : held (fieldAt 2) := (Interface149.eightAll _ _).mpr ⟨2,rfl,rfl⟩
  have seen := (puts APFPaper5.K1.SideAndRing.knock (show APFPaper5.K1.SideAndRing.knock = APFPaper5.K1.SideAndRing.knock from rfl) _ init).2
  rw [e] at seen
  exact signChanged (x := fieldAt 2) (y := fieldAt 0) (by decide +kernel) seen

theorem twoKnocks : APFPaper5.K1.SideAndRing.knock (APFPaper5.K1.SideAndRing.knock (fieldAt 0)) = fieldAt 2 := by
  have step (i : Fin 4) : APFPaper5.K1.SideAndRing.knock (fieldAt i) = fieldAt (i+1) := Prepare150.phaseStep i
  rw [step,step]
  rfl

theorem notOneCommutingMap (f : Reading → Reading)
    (same : ∀ z, f (APFPaper5.K1.SideAndRing.knock z) = APFPaper5.K1.SideAndRing.knock (f z)) :
    ¬ (f (fieldAt 0) = fieldAt 0 ∧ f (fieldAt 2) = fieldAt 0) := by
  rintro ⟨keep,merge⟩
  have e := congrArg f twoKnocks
  rw [same,same,keep,twoKnocks,merge] at e
  exact Bool.false_ne_true (congrFun (congrArg Prod.snd e) 3)

end Seeker.Recovery302
