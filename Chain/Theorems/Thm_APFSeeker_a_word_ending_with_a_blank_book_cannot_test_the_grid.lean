/-
APF Foundation Ledger — private research, Seeker 258
name: APFSeeker_a_word_ending_with_a_blank_book_cannot_test_the_grid
title: Any successful word ending with a blank book can run with the same marks on any other field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 2 gauge supplement v2.14, APFOne, Arrival255, Start256, Frame257.
statement: Any successful word ending with a blank book can run with the same marks on any other field. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_IncomingGate258

set_option autoImplicit false

namespace Seeker.Gate258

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
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256

theorem noGridKey {g h : Ctx} (w : Word Fr g h) {x : St g} {z : St h}
    (r : Executes step w x z) (b : blank z) :
    ∀ j, (Sum.inl j : Rec gTwo) ∉ charge w := by
  intro j use
  have lit := (First224.bookLaw w r j).mpr (Or.inr use)
  rw [b j] at lit
  contradiction

theorem repeatStep {g h : Ctx} (f : Fr g h)
    (c : ∀ j, (Sum.inl j : Rec gTwo) ∉ keptFrag gTwo g h f)
    {x y : St g} (e : x.2 = y.2) (r : runs f x) :
    runs f y ∧ (act f x).2 = (act f y).2 := by
  cases f with
  | marks =>
    obtain ⟨a,m⟩ := x
    obtain ⟨b,n⟩ := y
    change m = n at e
    subst n
    exact ⟨r,rfl⟩
  | knockBoth => exact ⟨trivial,congrArg (fun m => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond m)) e⟩
  | @grid a a' m f =>
    have none (j : TiedGrid.Rc) (key : j ∈ TiedGrid.kf f) : False :=
      c j (Finset.mem_map.mpr ⟨j,key,rfl⟩)
    cases f with
    | tick1 | tick2 => exact ⟨trivial,e⟩
    | rd side p s | mk side p s =>
      exact (none (TiedGrid.wayRec side a p s) (Finset.mem_singleton_self _)).elim
    | rdPair p s | mkPair p s =>
      exact (none (TiedGrid.pairRec a p s) (Finset.mem_singleton_self _)).elim

theorem repeatWord {g h : Ctx} (w : Word Fr g h)
    (c : ∀ j, (Sum.inl j : Rec gTwo) ∉ charge w)
    {x y : St g} {z : St h} (e : x.2 = y.2) (r : Executes step w x z) :
    ∃ t, Executes step w y t ∧ z.2 = t.2 := by
  induction w with
  | nil => cases r; exact ⟨_,rfl,e⟩
  | cons f w ih =>
    obtain ⟨_,⟨ok,rfl⟩,tail⟩ := r
    obtain ⟨a,b⟩ := repeatStep f (fun j used => c j (Finset.mem_union_left _ used)) e ok
    obtain ⟨t,u,v⟩ := ih (fun j used => c j (Finset.mem_union_right _ used)) b tail
    exact ⟨t,⟨_,⟨a,rfl⟩,u⟩,v⟩

theorem blankTransfer {g h : Ctx} (w : Word Fr g h) {x y : St g} {z : St h}
    (e : x.2 = y.2) (r : Executes step w x z) (b : blank z) (a : blank y) :
    ∃ t, Executes step w y t ∧ z.2 = t.2 ∧ blank t := by
  have c := noGridKey w r b
  obtain ⟨t,u,v⟩ := repeatWord w c e r
  refine ⟨t,u,v,fun j => ?_⟩
  by_contra miss
  have q := (First224.bookLaw w u j).mp (Bool.eq_true_of_not_eq_false miss)
  exact q.elim (fun h => Bool.false_ne_true ((a j).symm.trans h)) (c j)

end Seeker.Gate258
