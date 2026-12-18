/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_the_unsettled_gate_is_detectable_but_is_no_listed_distinction_of_the_original_world
title: The same paid history exposes a first response outside the original recorded distinctions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The same paid history exposes a first response outside the original recorded distinctions. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThreeStartsForTheWithdrawnSignAndTheirFiniteTransitionCertificate
import Theorems.Thm_APFOne_in_the_one_world_each_distinction_is_fixed_by_what_can_follow_and_a_word_that_keeps_no_record_changes_no_record_of_the_grid_no_side_of_the_marks_and_no_distinction

set_option autoImplicit false

namespace Seeker.Response284

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}


theorem offList (h : served C hr b w s (3,3)) :
    let u := w.append (program withdraw)
    let t := finish withdraw s
    Complete C hr b u t ∧ charge (program withdraw) = ∅ ∧
    (context89 s.2 0).2 0 = false ∧ (context89 t.2 0).2 0 = true ∧
    Complete C hr b (u.append (readCell (.inr (Timed150.j 0 0)))) t ∧
    (∀ f : APFOne.St gTwo → Bool, APFOne.Delta gTwo f → f t = f s) ∧
    ¬APFOne.Delta gTwo (fun x => (context89 x.2 0).2 0) := by
  have run := allCuts h withdraw
  obtain ⟨e,z,_,_,_,r⟩ := many withdraw s (h.2.1 0)
  have a : context89 s.2 0 = held 3 := h.2.2.1
  have l : (context89 s.2 0).2 0 = false := by rw [a]; rfl
  have m : (context89 (finish withdraw s).2 0).2 0 = true := by rw [r,a]; rfl
  have all : ∀ f : APFOne.St gTwo → Bool, APFOne.Delta gTwo f → f (finish withdraw s) = f s :=
    APFOne.a_closed_word_that_keeps_no_record_changes_no_distinction_of_the_one_world
      gTwo (program withdraw) s (finish withdraw s) z e
  refine ⟨run,z,l,m,(gateAtCut run).2.1 m,all,?_⟩
  intro hf
  have eq := all (fun x => (context89 x.2 0).2 0) hf
  exact Bool.false_ne_true (l.symm.trans (eq.symm.trans m))

theorem actualOffList (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (n : ℕ) :
    let u := (((startLeg 0 0).append resetWord).append (laps101 n)).append both
    let t := insideEnd (next (room101 n (source home)))
    served C hr b (u.append insideWord) t (3,3) ∧
    Complete C hr b (((u.append insideWord).append (program withdraw)).append
      (readCell (.inr (Timed150.j 0 0)))) (finish withdraw t) ∧
    ¬APFOne.Delta gTwo (fun x => (context89 x.2 0).2 0) := by
  have start := ((Orient283.named C hc hr b).2.2.2 n).1
  have a := insidePaid (commonPaid start)
  obtain ⟨_,_,_,_,u,_,ne⟩ := offList a
  exact ⟨a,u,ne⟩

end Seeker.Response284
