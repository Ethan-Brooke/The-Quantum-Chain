/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_every_original_word_on_the_three_spent_keys_gives_the_same_answer_when_the_home_columns_match
title: Every three-key word compares its two inputs through aligned home columns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, original APFOne and Paper 6 grid, 111A item 3, Seeker 115 and 116.
status: Supplied original world. The arbitrary length criterion is about the original gain.
statement: If the books and marks agree and home columns match up to the number of second-way ticks in the word, execution agrees for every typed word using the original three keys.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_matching_home_columns_survive_first_way_motion_second_way_motion_and_the_coupled_knock

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.MarkGrid (tickField onlyAt behind ahead)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField tickFirst tickSecond swapJ zeroJ gainPair onlyAtJ)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state joint field num)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)
open Seeker.FlightSymbol (Slice gain advance impulse exchange)
open Seeker.Dispatch (keys Room)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101 roomAdd101)
open Seeker.Return (satisfies)
open Seeker.Order102 (previous102)
open Seeker.Price086 (bill86)
open Seeker.Reuse116

namespace Seeker.Before117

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

/-- The two compared copies are used in the proof only. The original home write
itself discards the rest of the field, so the continuation can be arbitrary. -/
private theorem onWrite {m : MCtx} {j : Ctx}
    (x y : St ((0,0),m)) (w : Word Fr ((0,0),m) j)
    (book : x.1.1 = y.1.1) (marks : x.2 = y.2) {t : ℕ}
    (cols : Matches 0 t x.1.2 y.1.2) :
    let f : Fr ((0,0),m) ((0,0),m) := .grid m (.mkPair (0,0) site false)
    (∃ z, Executes step (.cons f w) x z) ↔ ∃ z, Executes step (.cons f w) y z := by
  intro f
  obtain ⟨v,s,hv,hs,eq⟩ := cols 0 (by simp [due])
  have e : (state v x).1.2 site site = (state s y).1.2 site site := eq site
  have same : runs f (state v x) ↔ runs f (state s y) := by
    change TwoWaysGrid.pairOpen false ((state v x).1.2 site site) ↔
      TwoWaysGrid.pairOpen false ((state s y).1.2 site site)
    rw [e]
  have after : act f (state v x) = act f (state s y) := by
    refine Prod.ext (Prod.ext ?_ ?_) marks
    · change Function.update x.1.1 (TiedGrid.pairRec (0,0) site false) true =
        Function.update y.1.1 (TiedGrid.pairRec (0,0) site false) true
      rw [book]
    · change onlyAtJ site site (gainPair false ((state v x).1.2 site site)) =
        onlyAtJ site site (gainPair false ((state s y).1.2 site site))
      rw [e]
  rw [← CornerScalar.word v hv (.cons f w) x,← CornerScalar.word s hs (.cons f w) y,
    consRun,consRun,same,after]

theorem sameExecution {g h : Ctx} (w : Word Fr g h) :
    ∀ (x y : St g), charge w ⊆ keys → x.1.1 = y.1.1 → x.2 = y.2 →
    Matches g.1.2 (seconds w) x.1.2 y.1.2 →
    ((∃ z, Executes step w x z) ↔ ∃ z, Executes step w y z) := by
  induction w with
  | nil => exact fun x y _ _ _ _ => ⟨fun _ => ⟨y,rfl⟩,fun _ => ⟨x,rfl⟩⟩
  | @cons g h j f w ih =>
    intro x y pay book marks cols
    have cost : keptFrag gTwo g h f ⊆ keys := Finset.Subset.trans Finset.subset_union_left pay
    have rest : charge w ⊆ keys := Finset.Subset.trans Finset.subset_union_right pay
    have pass (test : runs f x ↔ runs f y)
        (b : (act f x).1.1 = (act f y).1.1) (m : (act f x).2 = (act f y).2)
        (c : Matches h.1.2 (seconds w) (act f x).1.2 (act f y).1.2) :
        (∃ z, Executes step (.cons f w) x z) ↔ ∃ z, Executes step (.cons f w) y z := by
      rw [consRun,consRun,test,ih _ _ rest b m c]
    cases f with
    | marks a f =>
      simp only [seconds,secondFrag,zero_add] at cols
      apply pass _ book _ cols
      · change APFMark.Words.runs f x.2 ↔ APFMark.Words.runs f y.2
        rw [marks]
      · exact congrArg (APFMark.Words.act f) marks
    | knockBoth a =>
      apply pass Iff.rfl book _ (coupledMotion (by simpa only [seconds,secondFrag,zero_add] using cols))
      exact congrArg (fun z => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond z)) marks
    | @grid c c' m f =>
      have key := oneKey m f cost
      cases f with
      | rd | rdPair =>
        simp only [seconds,secondFrag,secondGrid,zero_add] at cols
        apply pass _ book marks cols
        change x.1.1 _ = true ↔ y.1.1 _ = true
        rw [book]
      | tick1 =>
        exact pass Iff.rfl book marks (firstMotion _ (by
          simpa only [seconds,secondFrag,secondGrid,zero_add] using cols))
      | tick2 => exact pass Iff.rfl book marks (secondMotion cols)
      | mk a p s =>
        have e := key (TiedGrid.wayRec a c p s) (Finset.mem_singleton_self _)
        cases e
      | mkPair p s =>
        obtain ⟨i,j⟩ := c
        have e := key (TiedGrid.pairRec (i,j) p s) (Finset.mem_singleton_self _)
        simp only [TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl,rfl,rfl⟩ := e
        exact onWrite x y w book marks cols

end Seeker.Before117
