/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_both_parts_of_one_native_run_can_be_rejoined_with_all_positive_guards
title: Preserve the same word using the grid execution and an independently successful mark path
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: Preserve the same word using the grid execution and an independently successful mark path. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_all_mark_reads_and_coupled_knocks_run_in_order_on_any_grid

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

theorem rejoin (a : GCtx) {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (run : Executes step w x y) {s : St (a,g.2)} {t : St (a,h.2)}
    (ok : Executes step (markPath a w) s t) :
    Executes step w (x.1,s.2) (y.1,t.2) := by
  induction w with
  | nil =>
    cases run
    change s = t at ok
    cases ok
    rfl
  | cons f w ih =>
    obtain ⟨u,⟨r,rfl⟩,e⟩ := run
    cases f with
    | grid b f =>
      rw [markPath] at ok
      exact ⟨_,⟨r,rfl⟩,ih (s := s) e ok⟩
    | marks c f =>
      rw [markPath] at ok
      obtain ⟨_,⟨z,rfl⟩,v⟩ := ok
      exact ⟨_,⟨z,rfl⟩,ih e v⟩
    | knockBoth c =>
      obtain ⟨_,⟨_,rfl⟩,v⟩ := ok
      exact ⟨_,⟨trivial,rfl⟩,ih e v⟩

theorem mixClass (C : NNReal) (x y : Room) (c : cls C x = cls C y) :
    cls C (mix x y) = cls C x := by
  have eq : InClass C gTwo x = InClass C gTwo y :=
    congrArg (Quot.lift (InClass C gTwo) (fun _ _ e => e)) c
  apply Quot.sound
  funext v
  obtain ⟨g,w⟩ := v
  apply propext
  constructor
  · rintro ⟨⟨t,r⟩,k⟩
    have m : InClass C gTwo y ⟨(gTwo.1,g.2),markPath gTwo.1 w⟩ := by
      refine ⟨⟨_,marksGo gTwo.1 w r y.1⟩,le_trans ?_ k⟩
      exact Nat.cast_le.mpr (Finset.card_le_card (markCost gTwo.1 w))
    rw [← eq] at m
    obtain ⟨q,d⟩ := m.1
    exact ⟨⟨_,rejoin gTwo.1 w r d⟩,k⟩
  · intro h
    have a := h
    rw [eq] at a
    obtain ⟨⟨p,r⟩,k⟩ := h
    obtain ⟨q,s⟩ := a.1
    exact ⟨⟨_,Gate258.mixWord w r s⟩,k⟩

theorem mixTask (C : NNReal) (hr : Respects C) (x y : Room)
    (a : satisfies C hr x) (b : satisfies C hr y) :
    satisfies C hr (mix x y) := by
  intro t ht
  have l := a t ht
  have r := b t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val x = true at l
  change d.val y = true at r
  change d.val (mix x y) = true
  rcases Finset.mem_insert.mp hd with e | i
  · subst d
    exact l
  · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp i
    exact r

end Seeker.Cross261
