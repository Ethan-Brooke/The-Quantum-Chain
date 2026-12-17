/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_a_common_native_word_cannot_copy_the_remaining_way_bit
title: Every successful word updates the book by its kept grid keys and cannot copy a book bit into the field or marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: Every successful word updates the book by its kept grid keys and cannot copy a book bit into the field or marks. The first registration is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheFirstWayEntryAndOneCommonTurn

set_option autoImplicit false

namespace Seeker.First224

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Homes223 (ready setup turned kick)
open Seeker.Split146 (pre gain key packetKey)
open Seeker.TwoHomes145 (extra)

theorem gridBook {g h : TiedGrid.Ctx} (f : TiedGrid.Fr g h)
    (x : TiedGrid.St) (ok : TiedGrid.runs f x) (k : TiedGrid.Rc) :
    (TiedGrid.act f x).1 k = true ↔ x.1 k = true ∨ k ∈ TiedGrid.kf f := by
  cases f with
  | rd w p s =>
    change x.1 k = true ↔ _ ∨ k ∈ ({TiedGrid.wayRec w g p s} : Finset TiedGrid.Rc)
    rw [Finset.mem_singleton]
    exact ⟨Or.inl,fun h => h.elim id (fun e => by rw [e]; exact ok)⟩
  | rdPair p u =>
    change x.1 k = true ↔ _ ∨ k ∈ ({TiedGrid.pairRec g p u} : Finset TiedGrid.Rc)
    rw [Finset.mem_singleton]
    exact ⟨Or.inl,fun h => h.elim id (fun e => by rw [e]; exact ok)⟩
  | mk w p s =>
    by_cases e : k = TiedGrid.wayRec w g p s <;>
      simp [TiedGrid.act,TiedGrid.made,TiedGrid.kf,Function.update,e]
  | mkPair p u =>
    by_cases e : k = TiedGrid.pairRec g p u <;>
      simp [TiedGrid.act,TiedGrid.madePair,TiedGrid.kf,Function.update,e]
  | tick1 | tick2 => simp [TiedGrid.act,TiedGrid.kf]

theorem bookStep {g h : Ctx} (f : Fr g h) (x : St g) (ok : runs f x) (k : TiedGrid.Rc) :
    (act f x).1.1 k = true ↔ x.1.1 k = true ∨ Sum.inl k ∈ keptFrag gTwo g h f := by
  cases f with
  | grid b u =>
    simp only [act,keptFrag,Finset.mem_map,inlE,Function.Embedding.coeFn_mk,
      Sum.inl.injEq,exists_eq_right]
    exact gridBook u x.1 ok k
  | marks | knockBoth => simp [act,keptFrag,Finset.mem_map,inrE]

theorem bookLaw {g h : Ctx} (w : Word Fr g h) {x : St g} {z : St h}
    (e : Executes step w x z) (k : TiedGrid.Rc) :
    z.1.1 k = true ↔ x.1.1 k = true ∨ Sum.inl k ∈ charge w := by
  induction w with
  | nil =>
    subst z
    simp [charge,keptByFragments]
  | cons f w ih =>
    obtain ⟨y,hs,rest⟩ := e
    obtain ⟨ok,rfl⟩ := hs
    rw [ih rest,bookStep f _ ok,or_assoc]
    simp only [charge,keptByFragments,Finset.mem_union]

theorem separateStep {g h : Ctx} (f : Fr g h) (x y : St g) :
    (x.2 = y.2 → (act f x).2 = (act f y).2) ∧
    (x.1.2 = y.1.2 → (act f x).1.2 = (act f y).1.2) := by
  cases f with
  | grid b u =>
    cases u <;> simp only [act,TiedGrid.act,TiedGrid.made,TiedGrid.madePair] <;>
      exact ⟨id,fun h => by rw [h]⟩
  | marks | knockBoth => exact ⟨fun h => by simp only [act,h],fun h => by simp only [act,h]⟩

theorem separate {g h : Ctx} (w : Word Fr g h) {x y : St g} {p q : St h}
    (e : Executes step w x p) (d : Executes step w y q) :
    (x.2 = y.2 → p.2 = q.2) ∧ (x.1.2 = y.1.2 → p.1.2 = q.1.2) := by
  induction w with
  | nil => subst p; subst q; exact ⟨id,id⟩
  | cons f w ih =>
    obtain ⟨u,⟨_,rfl⟩,ep⟩ := e
    obtain ⟨v,⟨_,rfl⟩,eq⟩ := d
    have i := ih ep eq
    have j := separateStep f x y
    exact ⟨i.1 ∘ j.1,i.2 ∘ j.2⟩

end Seeker.First224
