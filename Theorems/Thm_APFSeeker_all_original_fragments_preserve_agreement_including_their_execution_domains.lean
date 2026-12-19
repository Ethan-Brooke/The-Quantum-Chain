/-
APF Foundation Ledger — private research, Seeker 297
name: APFSeeker_all_original_fragments_preserve_agreement_including_their_execution_domains
title: All original fragments preserve agreement including their execution domains
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295, 296 and master c9a3405e.
statement: All original fragments preserve agreement including their execution domains. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheInnerCopyInTheSelectionWireAndTheTwoOriginalArrivals

set_option autoImplicit false

namespace Seeker.Return297

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)
open Seeker.Track294 (view turn checked)
open APFSib.Predictor (run SameFuture)
open Seeker.Contact (Memory)
open APFMark.Inside (drawCell sideAt)
open Seeker.Track294 (afterTwo twiceRoom twiceWord)
open Seeker.Fold296
open APFOne.ReturnTest
open APFOne.FieldContinuation (terminal Tree answer)

open APFMark.Inside (knockFirstWire knockSecondWire)

/-- The same guards and value agreement at the actual output, for each
    fragment. This uses the two wire identities from compact 097. -/
theorem one {g k : Ctx} (f : Fr g k) {x y : St g} (a : agrees x y) :
    (runs f x ↔ runs f y) ∧ agrees (act f x) (act f y) := by
  obtain ⟨grid,l,r⟩ := a
  cases f with
  | grid b u =>
    refine ⟨?_,congrArg (APFPaper6.TiedGrid.act u) grid,l,r⟩
    change APFPaper6.TiedGrid.runs u x.1 ↔ APFPaper6.TiedGrid.runs u y.1
    rw [grid]
  | marks a u =>
    cases u with
    | read i =>
      exact ⟨iff_of_eq (congrArg (fun t => t = true) (l i)),grid,l,r⟩
    | wire w =>
      exact ⟨Iff.rfl,grid,APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree
        _ w _ _ l r⟩
  | knockBoth a =>
    have h := APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree
      twoModulators knockSecondWire _ _ l r
    rw [(APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two x.2).2,
      (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two y.2).2] at h
    have k := APFMark.Words.a_wire_takes_states_that_agree_in_value_to_states_that_agree
      twoModulators knockFirstWire _ _ h.1 h.2
    rw [(APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).1,
      (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two _).1] at k
    exact ⟨Iff.rfl,congrArg (fun z : APFPaper6.TiedGrid.St => (z.1,turnField z.2)) grid,k⟩

theorem moves {g k : Ctx} (w : Word Fr g k) {x y : St g} (a : agrees x y) :
    agrees (terminal w x) (terminal w y) ∧
      ((∃ z, Executes step w x z) ↔ ∃ z, Executes step w y z) := by
  induction w with
  | nil => exact ⟨a,iff_of_true ⟨x,rfl⟩ ⟨y,rfl⟩⟩
  | cons f w ih =>
    obtain ⟨d,e⟩ := one f a
    obtain ⟨h,t⟩ := ih e
    refine ⟨h,?_,?_⟩
    · rintro ⟨z,_,⟨b,rfl⟩,p⟩
      obtain ⟨u,v⟩ := t.mp ⟨z,p⟩
      exact ⟨u,_,⟨d.mp b,rfl⟩,v⟩
    · rintro ⟨z,_,⟨b,rfl⟩,p⟩
      obtain ⟨u,v⟩ := t.mpr ⟨z,p⟩
      exact ⟨u,_,⟨d.mpr b,rfl⟩,v⟩

theorem reached {g k : Ctx} (w : Word Fr g k) {x : St g} {z : St k}
    (h : Executes step w x z) : z = terminal w x := by
  induction w with
  | nil => exact h.symm
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,run⟩ := h
    exact ih run

end Seeker.Return297
