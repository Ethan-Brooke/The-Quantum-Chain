/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_the_grid_path_retains_every_field_guard_and_accounts_for_every_missing_turn
title: Every grid guard runs in order with exactly the removed common turns accounted for
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: Every grid guard runs in order with exactly the removed common turns accounted for. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_common_turn_moves_through_a_whole_execution_and_is_invisible_to_its_profile

set_option autoImplicit false

namespace Seeker.Cross261

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

theorem gridGo (b : MCtx) {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (p : Executes step w x y) (m : APFMark.Words.St b) :
    ∃ F : TiedGrid.St, Executes step (gridPath b w) (x.1,m) (F,m) ∧
      shift^[turns w] F = y.1 := by
  induction w with
  | nil => cases p; exact ⟨_,rfl,rfl⟩
  | cons f w ih =>
    obtain ⟨u,⟨r,rfl⟩,e⟩ := p
    obtain ⟨F,go,hF⟩ := ih e
    cases f with
    | grid c f =>
      rw [turns,gridPath]
      exact ⟨F,⟨_,⟨r,rfl⟩,go⟩,hF⟩
    | marks a f =>
      rw [turns,gridPath]
      exact ⟨F,go,hF⟩
    | knockBoth a =>
      have d : Executes step (gridPath b w) (spin 1 (g := (a,b)) (x.1,m)) (F,m) := go
      refine ⟨shift^[3] F,back _ d,?_⟩
      change shift^[turns w] (shift (shift^[3] F)) = y.1
      have t : shift (shift^[3] F) = F :=
        congrArg Prod.fst (cancel (g := (a,b)) (F,m))
      exact (congrArg (shift^[turns w]) t).trans hF

end Seeker.Cross261
