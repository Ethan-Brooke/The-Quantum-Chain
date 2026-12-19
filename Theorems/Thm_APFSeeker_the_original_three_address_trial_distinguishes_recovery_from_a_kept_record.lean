/-
APF Foundation Ledger — private research, Seeker 300
name: APFSeeker_the_original_three_address_trial_distinguishes_recovery_from_a_kept_record
title: The original three address trial distinguishes recovery from a kept record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master f8615fb0 and Seeker 299.
statement: All four successful tests, the price of every complete history, exact recorded tasks and the profile predicate outside the original domain. The descent guard follows from the capacity bound.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_original_history_checks_both_settled_signs_and_both_values_of_the_changing_gate

set_option autoImplicit false

namespace Seeker.Record300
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

variable {C : NNReal} {n : Fin 4}

open APFOne.TicksBeforePair (site)
open APFPaper5.K1.SideAndRing (held)

/-- The original task, a pair of successful opposite readings round an
    empty-kept update, and the complete charged family. No completeness
    assumption on records is used. -/
theorem named300 (C : NNReal) (hc : 1 ≤ C) :
    ∃ (hr : Respects C) (n : Fin 4), ready n ∧
      APFB06.SentenceElevenNarrow (Record := Rec) step resource calibration (cap C)
        (Retarget.domain C hr) protocols keptFrag
        (fun g p s t => suff g p s (Retarget.tasks C hr g t)) ∧
      ∀ b : Bool, HeldGrid138.OriginalRun C hr b 0 ∧
      let a := room n []
      let x := room n (returning 3)
      let y := room n (returning 4)
      let read := fun i v => Tap150.calibrated (Timed150.j 0 i) v (a.2.1 0)
      let p := (startLeg 0 n.val).append (read 3 true)
      let q := p.append (commands (returning 3))
      let first := q.append (read 1 true)
      let last := first.append (command 0)
      let changed := last.append (read 1 false)
      let finish := changed.append (read 3 false)
      held (context89 a.2 0) ∧ ¬ held (context89 x.2 0) ∧ held (context89 y.2 0) ∧
      Complete C hr b p a ∧ Complete C hr b q x ∧ Complete C hr b first x ∧
      charge (command 0) = ∅ ∧ Executes step (command 0) x y ∧
      Complete C hr b last y ∧ Complete C hr b changed y ∧ Complete C hr b finish y ∧
      (∃ F : APFB01.PhysicalState (InClass C gTwo) → Bool,
        F (APFB01.physicalClass (InClass C gTwo) x) = true ∧
        F (APFB01.physicalClass (InClass C gTwo) y) = false ∧
        (∀ z : Room, InClass C gTwo z
          ⟨gTwo,Cells151.readCell (.inr (Timed150.j 0 1))⟩ ↔
          F (APFB01.physicalClass (InClass C gTwo) z) = true) ∧
        F ∉ Retarget.domain C hr gTwo) ∧
      (∀ (w : LocalWord) (z : Room), Complete C hr b w z →
        ∀ t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo),
          APFB06.RecordedBy (Record := Rec) step resource calibration (cap C)
            (Retarget.domain C hr) protocols
            (fun g m s d => suff g m s (Retarget.tasks C hr g d)) gTwo (charge w) t ↔
          t ∈ (alignTwo C hr site).carried) ∧
      Complete C hr b (prefixAt n (returning 4)) y ∧
      ∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo (launch b) ⟨g,finish.append u⟩ ↔
        InClass C gTwo (launch b) ⟨g,(prefixAt n (returning 4)).append u⟩ := by
  let hr : Respects C := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  obtain ⟨n,h,initial⟩ := Timing299.start C hc hr
  refine ⟨hr,n,h,history C hr,?_⟩
  intro b
  obtain ⟨ha,hx,hy,p,q,f,l,o,e,k,same⟩ := fourReads hc hr b h
  have run := (lastStep hc hr b h).2.2.1
  obtain ⟨F,law⟩ := physicalGate C hc hr 1
  obtain ⟨hi,lo⟩ := gateOne hc hr b h
  have on := (law (room n (returning 3))).1.trans hi
  have off := (law (room n (returning 4))).1.trans lo
  have missing : F ∉ Retarget.domain C hr gTwo := by
    intro listed
    let t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo) := ⟨F,listed⟩
    have eq : F (APFB01.physicalClass (InClass C gTwo) (room n (returning 3))) =
        F (APFB01.physicalClass (InClass C gTwo) (room n (returning 4))) :=
      congrFun (compareCuts hc hr b h (returning 3) (returning 4)).2 (Retarget.tasks C hr gTwo t)
    exact Bool.false_ne_true (off.symm.trans (eq.symm.trans on))
  exact ⟨(initial b).1,ha,hx,hy,p,q,f,lowEmpty,run,l,o,e,
    ⟨F,on,off,fun z => (law z).2,missing⟩,receipt C hr b,k,same⟩

end Seeker.Record300
