/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_all_first_sign_questions_retain_the_complete_original_trial_and_spent_keys
title: The original paid words realize all the first-sign questions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original trial, calibrated cell reads, the two contact signs and the command induction.
statement: For every prepare and test word the full task is retained. The last positive read is admitted exactly on the predicted answer, with the full spent-prefix union.
-/
import Theorems.Thm_APFSeeker_the_three_sign_commands_execute_and_restore_the_drive

set_option autoImplicit false

namespace Seeker.Origin188

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)



theorem extend (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (x : Gates) (u : List (Fin 3))
    (done : Complete C hr b w s) (both : ∀ i, value (s.2.1 i) = true)
    (start : context89 s.2 0 = (false,x)) :
    let z := result s u
    Complete C hr b (w.append (commands u)) z ∧
    (∀ i, value (z.2.1 i) = true) ∧ context89 z.2 0 = (false,run x u) ∧
    z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ context89 z.2 1 = context89 s.2 1 := by
  obtain ⟨go,pay,grid,listed,other,last⟩ := along u s x start
  have lit : ∀ i, value ((result s u).2.1 i) = true := fun i =>
    (congrArg value (congrFun listed i)).trans (both i)
  have task := Series150.keepsTask C hr s _ grid lit done.2.2.1
  exact ⟨addRun C hr b _ _ _ _ done go pay task,lit,last,grid,listed,other⟩

theorem trial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : Fin 4) (hp : atPhase 0 (reached 0 n.val home) 0)
    (u v : List (Fin 3)) :
    let s := reached 0 n.val home
    let y := result s u
    let z := result y v
    Complete C hr b (prefixAt n u) y ∧
    Complete C hr b ((prefixAt n u).append (commands v)) z ∧
    z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ context89 z.2 1 = context89 s.2 1 ∧
    charge (probeAt n u v) = keys ∧
    (InClass C gTwo (launch b) ⟨gTwo,probeAt n u v⟩ ↔ answer u v = true) ∧
    (answer u v = true → Complete C hr b (probeAt n u v) z) ∧
    (residual C y ⟨gTwo,(commands v).append inspect⟩ ↔ answer u v = true) := by
  let s := reached 0 n.val home
  let y := result s u
  let z := result y v
  have start : context89 s.2 0 = (false,eight 0) := hp
  obtain ⟨a,lit,x,g,l,o⟩ := extend C hr b _ s _ u
    (beforeTests C hc hr b 0 n.val) (drawn 0 n.val) start
  obtain ⟨d,_,e,g',l',o'⟩ := extend C hr b (prefixAt n u) y _ v a lit x
  obtain ⟨ok,yes,paid⟩ := Cells151.completeRead C hr b _ z d (.inr (j 0 3))
  have bit : Cells151.bit z (.inr (j 0 3)) = answer u v :=
    (Timed150.rawGate 0 3 z).trans (congrFun (congrArg Prod.snd e) 3)
  rw [bit] at ok yes
  refine ⟨a,d,g'.trans g,l'.trans l,o'.trans o,paid,ok,yes,?_⟩
  have prior := Cells151.fromPrefix C _ y (prefixAt n u) a.1 a.2.2.2.1
  rw [← prior]
  simpa only [probeAt,inspect,Word.append_assoc] using ok

end Seeker.Origin188
