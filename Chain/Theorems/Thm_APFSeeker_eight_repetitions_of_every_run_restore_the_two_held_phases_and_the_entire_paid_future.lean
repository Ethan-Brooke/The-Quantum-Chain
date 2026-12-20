/-
APF Foundation Ledger — private research, Seeker 281
name: APFSeeker_eight_repetitions_of_every_run_restore_the_two_held_phases_and_the_entire_paid_future
title: Seven further runs undo any fixed run on the reached pair including every paid future
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 280 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: Seven further runs undo any fixed run on the reached pair including every paid future. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_move_of_the_two_rings_acts_on_the_actual_context_and_the_original_paid_trial

set_option autoImplicit false

namespace Seeker.Own281

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem normal (t : List Move) : ∃ e d, ∀ a, turns t a = rotate e d a := by
  induction t with
  | nil =>
    refine ⟨false,(0,0),?_⟩
    intro a
    simp [turns,rotate]
  | cons m t ih =>
    obtain ⟨e,d,h⟩ := ih
    cases m with
    | knock k =>
      by_cases f : k = 0
      · refine ⟨e,(d.1+1,d.2),?_⟩
        intro a
        cases e <;> simp [turns,phases,f,h,rotate,add_assoc]
      · refine ⟨e,(d.1,d.2+1),?_⟩
        intro a
        cases e <;> simp [turns,phases,f,h,rotate,add_assoc]
    | exch σ =>
      by_cases f : σ 0 = 0
      · exact ⟨e,d,fun a => by rw [turns,phases,if_pos f,h]⟩
      · refine ⟨!e,(d.2,d.1),?_⟩
        intro a
        rw [turns,phases,if_neg f,h]
        cases e <;> rfl

theorem eightRuns (t : List Move) (a : Pair) : (turns t)^[8] a = a := by
  obtain ⟨e,d,h⟩ := normal t
  rw [funext h]
  have twice : ∀ p q x : Fin 4, x+p+q+p+q+p+q+p+q = x := by decide
  cases e
  · exact Prod.ext (twice d.1 d.1 a.1) (twice d.2 d.2 a.2)
  · exact Prod.ext (twice d.2 d.1 a.1) (twice d.1 d.2 a.2)

theorem injective (t : List Move) : Function.Injective (turns t) := by
  intro a b e
  have d : (turns t)^[8] a = (turns t)^[8] b := congrArg ((turns t)^[7]) e
  exact (eightRuns t a).symm.trans (d.trans (eightRuns t b))

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem powers (h : served C hr b w s a) (t : List Move) (n : ℕ) :
    served C hr b (w.append (repeatWord (spell t) n)) ((run t)^[n] s) ((turns t)^[n] a) ∧
    ((run t)^[n] s).1 = s.1 := by
  induction n with
  | zero =>
    rw [repeatWord,Word.append_nil]
    exact ⟨h,rfl⟩
  | succ n ih =>
    rw [repeatWord,← Word.append_assoc,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨runPaid ih.1 t,(runGrid t _).trans ih.2⟩

theorem samePhase {v : LocalWord} {r : Room} (l : served C hr b w s a)
    (d : served C hr b v r a) (e : s.1 = r.1) : joined C hr b w v s r := by
  apply sameFuture C hr b w v s r l.1 d.1
  apply Quot.sound
  apply ReturnTest.agree_gives_same_profile
  refine ⟨e,fun i => (l.2.1 i).trans (d.2.1 i).symm,Profile186.cells s r ?_⟩
  intro i
  fin_cases i
  · exact l.2.2.1.trans d.2.2.1.symm
  · exact l.2.2.2.trans d.2.2.2.symm

theorem restore (h : served C hr b w s a) (t : List Move) :
    let v := (w.append (spell t)).append (repeatWord (spell t) 7)
    let r := (run t)^[7] (run t s)
    served C hr b v r a ∧ joined C hr b w v s r := by
  obtain ⟨p,g⟩ := powers (runPaid h t) t 7
  change served C hr b _ _ ((turns t)^[8] a) at p
  rw [eightRuns] at p
  exact ⟨p,samePhase h p (g.trans (runGrid t s)).symm⟩

end Seeker.Own281
