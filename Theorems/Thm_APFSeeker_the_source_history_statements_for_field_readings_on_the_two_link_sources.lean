/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_the_source_history_statements_for_field_readings_on_the_two_link_sources
title: Source history in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, SourceHistory144.lean and its original source and build records.
statement: On these exact two geometric alternatives at enough effective capacity, the upper word is admitted precisely when the earlier room carried opposite signs. The room's number here is a mathematical source predicate, not an acquired record.
-/
import Definitions.Def_APFSeeker_TheSourceHistoryForFieldReadingsOnTheTwoLinkSources

set_option autoImplicit false

namespace Seeker.SourceHistory144

open APFOne APFOne.Quarter APFPaper1.Continuation APFPaper6.TurnRule3

open Seeker.Sides143 (table)

/-- Clockwise/counterclockwise can be reversed independently between the two trials. -/
theorem value (checker rev : Bool) : total (table checker rev) = if checker then 0 else 2 := by
  cases checker <;> cases rev <;> decide +kernel

private theorem turnXY (a : V3 → ZMod 4) (L : LinksQ) (p : V3) :
    SibsFluxClosure.loopCount (turnLinksAll a L) 0 1 p = SibsFluxClosure.loopCount L 0 1 p := by
  simp only [SibsFluxClosure.loopCount, turnLinksAll, APFSib.Links.turnLinks]
  have e : APFPaper6.MarkGrid.ahead 1 (APFPaper6.MarkGrid.ahead 0 p) =
      APFPaper6.MarkGrid.ahead 0 (APFPaper6.MarkGrid.ahead 1 p) := rfl
  rw [e]
  abel

/-- Reorienting every site by an arbitrary site-dependent angle preserves the sum. -/
theorem reframe (a : V3 → ZMod 4) (L : LinksQ) : total (turnLinksAll a L) = total L := by
  unfold total
  rw [turnXY,turnXY]

/-- Any executed native preparation of any finite length retains the two-square sum. -/
theorem keeps {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h}
    (run : Executes stepQO w x y) : total y.1.2.1 = total x.1.2.1 :=
  congrArg (fun links => total links.1) (Origin142.keepsLinks w run)

/-- The earlier room already had the selected sum, even if the presented end is
in a changed site frame. Only the approached link table is specified at the end. -/
theorem earlier {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h}
    (run : Executes stepQO w x y) (checker rev : Bool) (a : V3 → ZMod 4)
    (arrives : y.1.2.1 = turnLinksAll a (table checker rev)) :
    total x.1.2.1 = if checker then 0 else 2 := by
  rw [← keeps w run, arrives, reframe, value]

/-- Even two different earlier rooms need distinct two-square sums before their
respective arbitrary native words can reach the two geometric alternatives. -/
theorem distinct {g₁ h₁ g₂ h₂ : Ctx} (u : Word Fr g₁ h₁) (v : Word Fr g₂ h₂)
    {x₁ : StQ g₁} {y₁ : StQ h₁} {x₂ : StQ g₂} {y₂ : StQ h₂}
    (hu : Executes stepQO u x₁ y₁) (hv : Executes stepQO v x₂ y₂)
    (r s : Bool) (a b : V3 → ZMod 4)
    (left : y₁.1.2.1 = turnLinksAll a (table false r))
    (right : y₂.1.2.1 = turnLinksAll b (table true s)) :
    total x₁.1.2.1 ≠ total x₂.1.2.1 := by
  rw [earlier u hu false r a left, earlier v hv true s b right]
  decide

/-- For the actual named starting rooms, neither choice of field seed nor global
reversal lets a single earlier native room generate both, with arbitrary words. -/
theorem noCommon {g : Ctx} (x : StQ g) (u v : Word Fr g gTwo)
    (b₁ b₂ r s : Bool) :
    ¬ (Executes stepQO u x (Trial143.launch (table false r) b₁) ∧
       Executes stepQO v x (Trial143.launch (table true s) b₂)) := by
  rintro ⟨hu,hv⟩
  have get (c rev b : Bool) {w : Word Fr g gTwo}
      (hw : Executes stepQO w x (Trial143.launch (table c rev) b)) :
      total x.1.2.1 = if c then 0 else 2 :=
    (keeps w hw).symm.trans (value c rev)
  have bad : (2 : ZMod 4) = 0 := (get false r b₁ hu).symm.trans (get true s b₂ hv)
  exact (by decide : (2 : ZMod 4) ≠ 0) bad

/-- Each alternative requires a nonzero count on the target. Thus a flat
earlier state cannot prepare even the checkerboard, whose *sum* is zero.
An arbitrary site reorientation of the proposed endpoint is allowed. -/
theorem targetRequired {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h}
    (run : Executes stepQO w x y) (checker rev : Bool) (a : V3 → ZMod 4)
    (arrives : y.1.2.1 = turnLinksAll a (table checker rev)) :
    SibsFluxClosure.loopCount x.1.2.1 0 1 ⟨0,2,0⟩ ≠ 0 := by
  have kept : y.1.2.1 = x.1.2.1 := congrArg Prod.fst (Origin142.keepsLinks w run)
  rw [← kept,arrives,turnXY]
  cases checker <;> cases rev <;> decide +kernel

/-- On these exact two geometric alternatives at enough effective capacity, the
upper word is admitted precisely when the earlier room carried opposite signs.
The room's number here is a mathematical source predicate, not an acquired record. -/
theorem upperAtSource (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (budget : 5 ≤ cap C gTwo) (k : Fin 2) {g : Ctx} (w : Word Fr g gTwo)
    (x : StQ g) (b checker rev : Bool)
    (run : Executes stepQO w x (Trial143.launch (table checker rev) b)) :
    Sides143.upper C b k (table checker rev) ↔ total x.1.2.1 = 0 := by
  have before : total x.1.2.1 = if checker then 0 else 2 :=
    (keeps w run).symm.trans (value checker rev)
  rw [Sides143.upperIff C hc hr budget b k checker rev,before]
  cases checker <;> decide

end Seeker.SourceHistory144
