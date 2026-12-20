/-
APF Foundation Ledger — private research, Seeker 296
name: APFSeeker_one_fixed_wire_on_the_named_service_keeps_exactly_the_eight_joint_classes
title: One fixed wire on the named service keeps exactly the eight joint classes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 220, 278, 291, 294, 295 and master c9a3405e.
statement: One fixed wire on the named service keeps exactly the eight joint classes. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_after_the_contact_all_paid_tests_agree_exactly_on_the_product_and_matrix

set_option autoImplicit false

namespace Seeker.Fold296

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

theorem launchGrid (xs : List Bool) (s : Room) :
    (Track294.stageAt 0 s (xs.map some)).1 = s.1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,Track294.stageAt,ih,Track294.moveGrid]
    rfl

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (p q : V3) :
    ∃ a : Pair, (∀ b, HeldGrid138.OriginalRun C hr b 0 ∧
      served C hr b (startLeg 0 0) home a) ∧
      ∀ d : Pair, ∃ xs : List Bool, xs.length ≤ 6 ∧ ∀ b : Bool,
        let w := Track294.commanded 0 (startLeg 0 0) (xs.map some)
        let s := Track294.stageAt 0 home (xs.map some)
        s.1 = home.1 ∧ served C hr b w s d ∧
        served C hr b (w.append send) (result s) (select d) ∧
        (Track294.joint (select d) = Track294.joint d ∧
          matrixOf (asOne (result s)) = matrixOf (asOne s)) ∧
        ∀ (v : LocalWord) (t : Room) (e : Pair), served C hr b v t e → t.1 = home.1 →
          (future C b (w.append send) (v.append send) ↔
            Track294.joint d = Track294.joint e ∧ matrixOf (asOne s) = matrixOf (asOne t)) := by
  obtain ⟨a,f,r⟩ := Switch295.named C hc hr
  refine ⟨a,f,fun d => ?_⟩
  obtain ⟨xs,n,h⟩ := r d
  refine ⟨xs,n,fun b => ?_⟩
  have k := (h b).1
  exact ⟨launchGrid xs home,k,paid k,maintains k p q,fun v t e z g =>
    (exactFutures k z ((launchGrid xs home).trans g.symm)).trans
      (Track294.actualView k.2.2 z.2.2 p q)⟩

end Seeker.Fold296
