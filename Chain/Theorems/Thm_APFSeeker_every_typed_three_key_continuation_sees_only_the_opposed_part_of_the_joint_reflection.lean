/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_every_typed_three_key_continuation_sees_only_the_opposed_part_of_the_joint_reflection
title: Every typed continuation inside the three spent keys preserves executability, the entire book and the entire mark memory
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: Every typed continuation inside the three spent keys preserves executability, the entire book and the entire mark memory. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_an_invisible_difference_survives_motion_and_drops_out_of_the_original_opposed_write

set_option autoImplicit false
namespace Seeker.Profile210
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

theorem staysRelated {g h : Ctx} (f : Fr g h) {x y : St g} {c : ℤ} (nc : c ≠ 0)
    (m : matchRoom (c,0) (g := g) x y) (k : keptFrag gTwo g h f ⊆ keys) :
    (runs f x ↔ runs f y) ∧ matchRoom (c,0) (g := h) (act f x) (act f y) := by
  have old (r : TiedGrid.Rc) (mm : Sum.inl r ∈ keys) : r = TiedGrid.pairRec (0,0) site false := by
    change Sum.inl r ∈ resource gTwo (pKeepTwo site).val at mm
    rw [ServingMotion.original_records] at mm
    simpa [inlE,inrE] using mm
  obtain ⟨book,marks,diff⟩ := m
  cases f with
  | marks _ a =>
    refine ⟨?_,book,congrArg (APFMark.Words.act a) marks,diff⟩
    change APFMark.Words.runs a x.2 ↔ APFMark.Words.runs a y.2
    rw [marks]
  | knockBoth _ =>
    exact ⟨Iff.rfl,book,congrArg (fun z => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond z)) marks,
      bothTurn diff⟩
  | @grid a b u f =>
    cases f with
    | rd _ _ _ | rdPair _ _ =>
      refine ⟨?_,book,marks,diff⟩
      change x.1.1 _ = true ↔ y.1.1 _ = true
      rw [book]
    | tick1 => exact ⟨Iff.rfl,book,marks,first diff⟩
    | tick2 => exact ⟨Iff.rfl,book,marks,second diff⟩
    | mk w p s =>
      have e := old (TiedGrid.wayRec w a p s) (k (by simp [keptFrag,TiedGrid.kf,inlE]))
      simp [TiedGrid.wayRec,TiedGrid.pairRec] at e
    | mkPair p s =>
      obtain ⟨i,j⟩ := a
      have e := old (TiedGrid.pairRec (i,j) p s) (k (by simp [keptFrag,TiedGrid.kf,inlE]))
      simp only [TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      refine ⟨test nc diff,?_,marks,(remade diff).2⟩
      change Function.update x.1.1 (TiedGrid.pairRec (0,0) site false) true =
        Function.update y.1.1 (TiedGrid.pairRec (0,0) site false) true
      rw [book]

theorem alongWord {g t : Ctx} (w : Word Fr g t) {c : ℤ} (nc : c ≠ 0) :
    ∀ x y, matchRoom (c,0) (g := g) x y → charge w ⊆ keys →
    ((∃ z, Executes step w x z) ↔ ∃ z, Executes step w y z) ∧
    ∀ z u, Executes step w x z → Executes step w y u → matchRoom (c,0) (g := t) z u := by
  induction w with
  | nil =>
    intro x y m _
    refine ⟨iff_of_true ⟨x,rfl⟩ ⟨y,rfl⟩,?_⟩
    rintro z u rfl rfl
    exact m
  | cons f w ih =>
    intro x y m sub
    obtain ⟨ok,rel⟩ := staysRelated f nc m (Finset.Subset.trans Finset.subset_union_left sub)
    obtain ⟨go,endpoints⟩ := ih _ _ rel (Finset.Subset.trans Finset.subset_union_right sub)
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨z,_,⟨a,rfl⟩,e⟩
      obtain ⟨q,l⟩ := go.mp ⟨z,e⟩
      exact ⟨q,_,⟨ok.mp a,rfl⟩,l⟩
    · rintro ⟨z,_,⟨a,rfl⟩,e⟩
      obtain ⟨q,l⟩ := go.mpr ⟨z,e⟩
      exact ⟨q,_,⟨ok.mpr a,rfl⟩,l⟩
    · rintro z u ⟨_,⟨_,rfl⟩,a⟩ ⟨_,⟨_,rfl⟩,b⟩
      exact endpoints z u a b

theorem agreement {x y : Room} {c : ℤ} (nc : c ≠ 0)
    (m : matchRoom (c,0) (g := gTwo) x y) : inView x y := by
  intro t w sub
  obtain ⟨go,h⟩ := alongWord w nc _ _ m sub
  exact ⟨go,fun z u a b => ⟨(h z u a b).1,(h z u a b).2.1⟩⟩
end

end Seeker.Profile210
