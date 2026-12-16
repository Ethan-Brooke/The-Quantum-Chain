/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_no_native_word_can_supply_the_exact_mixed_field_at_any_positive_round_or_hide_it_by_one_free_round
title: After a positive flight no execution at any price produces the requested whole field before or after a free step
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: After a positive flight no execution at any price produces the requested whole field before or after a free step. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_following_tick_cannot_fold_both_exposed_corners_inward

set_option autoImplicit false

namespace Seeker.Hands213
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.MarkGrid (ahead behind)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Relay212
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

open APFOne.OccupiedFlight APFOne.TurnWriter
open APFPaper6.TwoWaysGrid (JField)

theorem absent {n : ℕ} {X : Wave} (h : ends n X) (a : stays X)
    {F : JField} (e : form 0 F) (c d : ℂ) (hd : d ≠ 0) :
    see F ≠ mix c d X ∧ see F ≠ Mirror209.round (mix c d X) := by
  obtain ⟨s,t,_,b⟩ := blocked h a c d hd
  refine ⟨fun eq => b 0 (must e s t eq),?_⟩
  intro eq
  have f := width h a c d hd
  have g := shrink f 2
  have r := shrink g 0
  have z := must e (staysMove (staysMove (staysMove s 1) 2) 0)
    (bothMove (bothMove (bothMove t 1) 2) 0) eq
  have p := undo (k := 2) (distinctSites r (by decide)) z
  have q := undo (k := 1) (distinctSites g (by decide)) p
  exact b 0 (undo (k := 0) (distinctSites f (by decide)) q)

theorem forbidden (n : ℕ) (w : Word Fr gTwo gTwo) (z : Room)
    (e : Executes step w served z) (c d : ℂ) (hd : d ≠ 0) :
    see z.1.2 ≠ mix c d (flight (n+1)) ∧
    see z.1.2 ≠ Mirror209.round (mix c d (flight (n+1))) ∧
    see z.1.2 ≠ mix c d (Mirror209.round (flight (n+1))) := by
  have f : form 0 z.1.2 := along w e startForm
  obtain ⟨x,y⟩ := absent (tips n) (heldHere _) f c d hd
  rw [← advanceField]
  exact ⟨x,y,(absent (tips (n+1)) (heldHere _) f c d hd).1⟩

theorem fromLaunch (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : ℕ) (w : Word Fr gTwo gTwo) (z : Room)
    (e : Executes step (Coupling.trial.append w) (launch b) z)
    (c d : ℂ) (hd : d ≠ 0)
    (guard : n ≠ 0 ∨ c ≠ 0 ∨ charge (Coupling.trial.append w) = keys) :
    see z.1.2 ≠ mix c d (flight n) ∧
    see z.1.2 ≠ Mirror209.round (mix c d (flight n)) ∧
    see z.1.2 ≠ mix c d (Mirror209.round (flight n)) := by
  cases n with
  | zero =>
    rw [atZero]
    rcases guard with l|l|l
    · exact (l rfl).elim
    · obtain ⟨_,_,_,_,_,_,_,t⟩ := Mirror209.named C hc hr b
      obtain ⟨i,j,k⟩ := t w z e c d l hd
      exact ⟨i,k,j⟩
    · obtain ⟨i,j,k⟩ := threeKeys C hc hr b w z e l c d hd
      exact ⟨i,k,j⟩
  | succ n =>
    obtain ⟨y,g,f⟩ := (executes_append step _ _ _ _).mp e
    have eq : y = served := (Pair083.reached83 _ g).symm.trans
      (Pair083.reached83 _ (Mirror209.named C hc hr b).2.1.1)
    subst y
    exact forbidden n w z f c d hd
end

end Seeker.Hands213
