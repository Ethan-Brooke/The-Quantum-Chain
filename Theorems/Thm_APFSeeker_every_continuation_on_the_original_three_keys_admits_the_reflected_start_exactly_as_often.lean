/-
APF Foundation Ledger — private research, Seeker 240
name: APFSeeker_every_continuation_on_the_original_three_keys_admits_the_reflected_start_exactly_as_often
title: Every native word using only old addresses has the same execution domain on the reflected pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original grid, Homes223 and Relative225.
statement: Every native word using only old addresses has the same execution domain on the reflected pair. The native ticks and the detector offers are the specified continuations.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_reflected_input_tracks_both_native_clocks_and_every_return_to_the_old_pair_writer

set_option autoImplicit false

namespace Seeker.Fork240

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFMark.Inside (twoModulators)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

/- Two private decomposition lemmas from Seeker Before117.sameExecution.
The induction uses a new clock-indexed relation. No proportionality of columns is required. -/
private theorem consRun {g h j : Ctx} (f : Fr g h) (w : Word Fr h j) (x : St g) :
    (∃ z, Executes step (.cons f w) x z) ↔ runs f x ∧ ∃ z, Executes step w (act f x) z := by
  constructor
  · rintro ⟨z,u,⟨ok,rfl⟩,rest⟩
    exact ⟨ok,z,rest⟩
  · rintro ⟨ok,z,rest⟩
    exact ⟨z,_,⟨ok,rfl⟩,rest⟩

private theorem oneKey {a b : GCtx} (m : MCtx) (f : TiedGrid.Fr a b)
    (h : keptFrag gTwo (a,m) (b,m) (.grid m f) ⊆ keys)
    (r : TiedGrid.Rc) (hr : r ∈ TiedGrid.kf f) :
    r = TiedGrid.pairRec (0,0) site false := by
  have mm : (Sum.inl r : Rec gTwo) ∈ keys :=
    h (Finset.mem_map.mpr ⟨r,hr,rfl⟩)
  change Sum.inl r ∈ resource gTwo (pKeepTwo site).val at mm
  rw [ServingMotion.original_records] at mm
  rcases Finset.mem_union.mp mm with a | b
  · obtain ⟨s,hs,hh⟩ := Finset.mem_map.mp a
    exact (Sum.inl.inj hh.symm).trans (Finset.mem_singleton.mp hs)
  · obtain ⟨_,_,hh⟩ := Finset.mem_map.mp b
    cases hh

theorem oldOnly {g h : Ctx} (w : Word Fr g h) :
    ∀ (x y : St g), charge w ⊆ keys → x.1.1 = y.1.1 → x.2 = y.2 →
    reflect g.1.1 x.1.2 = y.1.2 →
    ((∃ z, Executes step w x z) ↔ ∃ z, Executes step w y z) := by
  induction w with
  | nil => exact fun x y _ _ _ _ => ⟨fun _ => ⟨y,rfl⟩,fun _ => ⟨x,rfl⟩⟩
  | @cons g h j f w ih =>
    intro x y pay book marks rot
    have cost : keptFrag gTwo g h f ⊆ keys := Finset.Subset.trans Finset.subset_union_left pay
    have rest : charge w ⊆ keys := Finset.Subset.trans Finset.subset_union_right pay
    have pass (testH : runs f x ↔ runs f y)
        (b : (act f x).1.1 = (act f y).1.1) (m : (act f x).2 = (act f y).2)
        (c : reflect h.1.1 (act f x).1.2 = (act f y).1.2) :
        (∃ z, Executes step (.cons f w) x z) ↔ ∃ z, Executes step (.cons f w) y z := by
      rw [consRun,consRun,testH,ih _ _ rest b m c]
    cases f with
    | marks a f =>
      apply pass _ book _ rot
      · change APFMark.Words.runs f x.2 ↔ APFMark.Words.runs f y.2
        rw [marks]
      · exact congrArg (APFMark.Words.act f) marks
    | knockBoth a =>
      apply pass Iff.rfl book _ ((knock a.1 x.1.2).symm.trans (congrArg turnField rot))
      exact congrArg (fun z => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond z)) marks
    | @grid c c' m f =>
      have k := oneKey m f cost
      cases f with
      | rd | rdPair =>
        apply pass _ book marks rot
        change x.1.1 _ = true ↔ y.1.1 _ = true
        rw [book]
      | tick1 =>
        exact pass Iff.rfl book marks ((firstTick _ x.1.2).symm.trans
          (congrArg (tickFirst _) rot))
      | tick2 =>
        exact pass Iff.rfl book marks ((secondTick _ _ x.1.2).symm.trans
          (congrArg (tickSecond _) rot))
      | mk a p s =>
        have e := k (TiedGrid.wayRec a c p s) (Finset.mem_singleton_self _)
        cases e
      | mkPair p s =>
        obtain ⟨i,j⟩ := c
        have e := k (TiedGrid.pairRec (i,j) p s) (Finset.mem_singleton_self _)
        simp only [TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl,rfl,rfl⟩ := e
        apply pass _ _ marks ((again x.1.2).symm.trans
          (congrArg (TwoWaysGrid.madePairF site false) rot))
        · change TwoWaysGrid.pairOpen false (x.1.2 site site) ↔
            TwoWaysGrid.pairOpen false (y.1.2 site site)
          rw [← rot]
          exact home _
        · exact congrArg (fun u => Function.update u (TiedGrid.pairRec (0,0) site false) true) book

end Seeker.Fork240
