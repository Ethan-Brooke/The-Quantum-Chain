/-
APF Foundation Ledger — private research, Seeker 295
name: APFSeeker_one_bit_completes_the_product_and_matrix_on_the_named_trial_without_setting_the_companion
title: One bit completes the product and matrix on the named trial without setting the companion
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 291, 293, 294 and master c9a3405e.
statement: One bit completes the product and matrix on the named trial without setting the companion. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_fixed_contact_between_switches_tests_the_missing_sign_and_restores_every_paid_future

set_option autoImplicit false

namespace Seeker.Switch295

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem reference (a : Pair) :
    indicator a = (Interface149.input a.1 == eight a.2 3) := by
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem blind (a : Pair) :
    let d := jPhase (jPhase a)
    view a = view d ∧ Interface149.input a.1 = Interface149.input d.1 ∧
    Interface149.input a.2 = Interface149.input d.2 ∧ indicator a ≠ indicator d := by
  refine ⟨(Track294.viewIff _ _).mpr (.inr rfl),?_⟩
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem completeView {v : LocalWord} {x : Room} {d : Pair} (h : served C hr b w s a)
    (k : served C hr b v x d) (p q : V3) :
    ((Track294.joint a = Track294.joint d ∧ matrixOf (asOne s) = matrixOf (asOne x)) ∧
        (ready C b (direct w true) ↔ ready C b (direct v true))) ↔ a = d := by
  rw [← Track294.actualView h.2.2 k.2.2 p q,(physical h true).1,(physical k true).1,
    ← resolvedByOne a d]
  cases indicator a <;> cases indicator d <;> simp

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, (∀ b, HeldGrid138.OriginalRun C hr b 0 ∧
        served C hr b (startLeg 0 0) home a) ∧
      ∀ d : Pair, ∃ xs : List Bool, xs.length ≤ 6 ∧ ∀ b : Bool,
        let w := Track294.commanded 0 (startLeg 0 0) (xs.map some)
        let s := Track294.stageAt 0 home (xs.map some)
        let y := shown (changed s)
        served C hr b w s d ∧
        Complete C hr b ((w.append Fiber220.pulse).append sense) y ∧
        context89 y.2 1 = context89 s.2 1 ∧
        Cells151.bit y (site 0) = indicator d ∧ Cells151.bit y (site 1) = !indicator d ∧
        (∀ t, ready C b (direct w t) ↔ t = indicator d) ∧
        served C hr b (direct w (indicator d)) (returnAt s) d ∧
        Withdraw191.joined C hr b w (direct w (indicator d)) s (returnAt s) := by
  obtain ⟨a,g,r⟩ := named C hc hr
  refine ⟨a,g,fun d => ?_⟩
  obtain ⟨xs,m,l⟩ := r d
  refine ⟨xs,m,fun b => ?_⟩
  have h := (l b).1
  obtain ⟨y,j,f,u⟩ := posted h
  exact ⟨h,y,j,f,u,fun t => (physical h t).1,(physical h _).2 rfl⟩

end Seeker.Switch295
