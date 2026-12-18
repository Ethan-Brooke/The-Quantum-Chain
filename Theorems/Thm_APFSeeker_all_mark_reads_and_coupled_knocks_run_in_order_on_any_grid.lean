/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_all_mark_reads_and_coupled_knocks_run_in_order_on_any_grid
title: The mark path keeps the order of every positive read and every actual coupled knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: The mark path keeps the order of every positive read and every actual coupled knock. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_CrossingTheTwoNativeSchedules261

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

theorem marksGo (a : GCtx) {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (p : Executes step w x y) (F : TiedGrid.St) :
    Executes step (markPath a w) (F,x.2) (shift^[turns w] F,y.2) := by
  induction w generalizing F with
  | nil => cases p; rfl
  | cons f w ih =>
    obtain ⟨t,⟨ok,rfl⟩,rest⟩ := p
    cases f with
    | grid b f => rw [turns,markPath]; exact ih rest F
    | marks c f => rw [turns,markPath]; exact ⟨_,⟨ok,rfl⟩,ih rest F⟩
    | knockBoth c => exact ⟨_,⟨trivial,rfl⟩,ih rest (shift F)⟩

theorem costs (a : GCtx) (b : MCtx) {g h : Ctx} (w : Word Fr g h) :
    charge (gridPath b w) ∪ charge (markPath a w) = charge w := by
  induction w with
  | nil => exact Finset.empty_union _
  | cons f w ih =>
    cases f with
    | grid c f =>
      change (_ ∪ charge (gridPath b w)) ∪ charge (markPath a w) = _ ∪ charge w
      rw [Finset.union_assoc,ih]
      rfl
    | marks c f =>
      change charge (gridPath b w) ∪ (_ ∪ charge (markPath a w)) = _ ∪ charge w
      rw [Finset.union_left_comm,ih]
      rfl
    | knockBoth c =>
      change charge (gridPath b w) ∪ (_ ∪ charge (markPath a w)) = _ ∪ charge w
      rw [Finset.union_left_comm,ih]
      rfl

theorem markCost (a : GCtx) {g h : Ctx} (w : Word Fr g h) :
    charge (markPath a w) ⊆ charge w := by
  exact Finset.Subset.trans Finset.subset_union_right (costs a g.2 w).le

theorem gridCost (b : MCtx) {g h : Ctx} (w : Word Fr g h) :
    charge (gridPath b w) ⊆ charge w := by
  exact Finset.Subset.trans Finset.subset_union_left (costs g.1 b w).le

end Seeker.Cross261
