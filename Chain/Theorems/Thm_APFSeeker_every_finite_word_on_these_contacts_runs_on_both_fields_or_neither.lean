/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_every_finite_word_on_these_contacts_runs_on_both_fields_or_neither
title: Every typed continuation on the permitted contacts runs on both states or neither
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: Every typed continuation on the permitted contacts runs on both states or neither. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_native_clocks_and_the_coupled_knock_transport_the_mixed_field
import Theorems.Thm_APFSeeker_all_first_way_contacts_and_the_original_pair_writer_preserve_the_comparison

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)

theorem overGrid {g h : GCtx} (m : MCtx) (f : TiedGrid.Fr g h)
    (pay : inside (keptFrag gTwo (g,m) (h,m) (.grid m f)))
    (r : TiedGrid.Rc) (hr : r ∈ TiedGrid.kf f) : allowed (.inl r) :=
  pay _ (Finset.mem_map.mpr ⟨r,hr,rfl⟩)

theorem oneStep {g h : Ctx} (f : Fr g h) (x y : St g)
    (pay : inside (keptFrag gTwo g h f)) (r : related (g:=g) g.1.2 x y) :
    (runs f x ↔ runs f y) ∧ related (g:=h) h.1.2 (act f x) (act f y) := by
  obtain ⟨book,marks,eq⟩ := r
  cases f with
  | marks a f =>
    refine ⟨?_,book,congrArg (APFMark.Words.act f) marks,eq⟩
    change APFMark.Words.runs f x.2 ↔ APFMark.Words.runs f y.2
    rw [marks]
  | knockBoth a =>
    exact ⟨Iff.rfl,book,
      congrArg (fun z => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond z)) marks,
      (onKnock a.2 x.1.2).symm.trans (congrArg turnField eq)⟩
  | @grid c c' m f =>
    have k := overGrid m f pay
    cases f with
    | rd | rdPair =>
      refine ⟨?_,book,marks,eq⟩
      change x.1.1 _ = true ↔ y.1.1 _ = true
      rw [book]
    | tick1 =>
      exact ⟨Iff.rfl,book,marks,(onFirst _ _ x.1.2).symm.trans
        (congrArg (tickFirst _) eq)⟩
    | tick2 =>
      exact ⟨Iff.rfl,book,marks,(onSecond _ x.1.2).symm.trans
        (congrArg (tickSecond _) eq)⟩
    | mk a p s =>
      have b : a = true := k (TiedGrid.wayRec a c p s) (Finset.mem_singleton_self _)
      subst a
      refine ⟨?_,?_,marks,(madeFirst _ x.1.2 p s).symm.trans
        (congrArg (TwoWaysGrid.madeFirstF p s) eq)⟩
      · change TwoWaysGrid.openFirstAt p s x.1.2 ↔ TwoWaysGrid.openFirstAt p s y.1.2
        rw [← eq,firstOpen]
      · exact congrArg (fun u => Function.update u (TiedGrid.wayRec true c p s) true) book
    | mkPair p s =>
      obtain ⟨i,j⟩ := c
      have e : TiedGrid.pairRec (i,j) p s = TiedGrid.pairRec (0,0) site false :=
        k _ (Finset.mem_singleton_self _)
      simp only [TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      refine ⟨?_,?_,marks,(remade x.1.2).symm.trans
        (congrArg (TwoWaysGrid.madePairF site false) eq)⟩
      · change TwoWaysGrid.pairOpen false (x.1.2 site site) ↔
          TwoWaysGrid.pairOpen false (y.1.2 site site)
        rw [← eq,homeOpen]
      · exact congrArg (fun u => Function.update u (TiedGrid.pairRec (0,0) site false) true) book

theorem allWords {g h : Ctx} (w : Word Fr g h) :
    ∀ (x y : St g), inside (charge w) → related (g:=g) g.1.2 x y →
    ((∃ z, Executes step w x z) ↔ ∃ z, Executes step w y z) ∧
    ∀ u v, Executes step w x u → Executes step w y v → related (g:=h) h.1.2 u v := by
  induction w with
  | nil =>
    intro x y _ eq
    refine ⟨⟨fun _ => ⟨y,rfl⟩,fun _ => ⟨x,rfl⟩⟩,?_⟩
    rintro u v rfl rfl
    exact eq
  | @cons g h j f w ih =>
    intro x y pay eq
    obtain ⟨iff1,eq1⟩ := oneStep f x y (fun a b => pay a (Finset.mem_union_left _ b)) eq
    obtain ⟨iff2,eq2⟩ := ih _ _ (fun a b => pay a (Finset.mem_union_right _ b)) eq1
    constructor
    · constructor
      · rintro ⟨v,_,⟨ok,rfl⟩,p⟩
        obtain ⟨z,q⟩ := iff2.mp ⟨v,p⟩
        exact ⟨z,_,⟨iff1.mp ok,rfl⟩,q⟩
      · rintro ⟨v,_,⟨ok,rfl⟩,p⟩
        obtain ⟨z,q⟩ := iff2.mpr ⟨v,p⟩
        exact ⟨z,_,⟨iff1.mpr ok,rfl⟩,q⟩
    · rintro u v ⟨_,⟨_,rfl⟩,p⟩ ⟨_,⟨_,rfl⟩,q⟩
      exact eq2 u v p q

end Seeker.Contact272
