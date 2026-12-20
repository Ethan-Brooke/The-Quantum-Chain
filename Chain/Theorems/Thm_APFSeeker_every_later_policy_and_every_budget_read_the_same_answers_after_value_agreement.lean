/-
APF Foundation Ledger — private research, Seeker 297
name: APFSeeker_every_later_policy_and_every_budget_read_the_same_answers_after_value_agreement
title: Every later policy and every budget read the same answers after value agreement
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295, 296 and master c9a3405e.
statement: Every later policy and every budget read the same answers after value agreement. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_all_original_fragments_preserve_agreement_including_their_execution_domains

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

theorem listed {g : Ctx} {x y : St g} (e : agrees x y) :
    SignInputs.listed x = SignInputs.listed y := by
  funext d
  obtain ⟨f,⟨u,rfl⟩|⟨i,rfl⟩⟩ := d
  · exact congrArg (APFPaper6.TiedGrid.readSide g.1 u) e.1
  · change sideAt _ _ i x.2 = sideAt _ _ i y.2
    rw [sideAt,sideAt,e.2.1 i,
      APFMark.Inside.states_that_agree_in_value_at_every_cell_read_alike _ _ _ e.2.1 e.2.2]

theorem policy {g : Ctx} {A : Type} (t : Tree A g) {x y : St g} (e : agrees x y) :
    answer t x = answer t y := by
  induction t with
  | leaf a => rfl
  | look test yes no ih jk =>
    simp only [answer,listed e,ih e,jk e]
  | attempt D u yes no ih jk =>
    have h := congrFun (agree_gives_same_profile D _ _ e) ⟨_,u⟩
    rw [answer,answer]
    split <;> rename_i h₁ <;> split <;> rename_i h₂
    · exact ih (moves u e).1
    · exact False.elim (h₂ (h.mp h₁))
    · exact False.elim (h₁ (h.mpr h₂))
    · exact jk e

theorem stable {x y : Room} (e : agrees x y) : stillAlike x y := by
  intro g u
  obtain ⟨m,h⟩ := moves u e
  refine ⟨h,?_⟩
  intro p q l r
  rw [reached u l,reached u r]
  exact ⟨m,fun D => agree_gives_same_profile D _ _ m,fun _ t => policy t m⟩

end Seeker.Return297
