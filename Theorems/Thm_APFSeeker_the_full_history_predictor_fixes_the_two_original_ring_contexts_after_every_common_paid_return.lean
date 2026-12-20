/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_the_full_history_predictor_fixes_the_two_original_ring_contexts_after_every_common_paid_return
title: Every joint ring context after any paid return is fixed by the remaining paid words
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: Every joint ring context after any paid return is fixed by the remaining paid words. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_paid_profile_keeps_every_interior_test_after_any_admitted_return_to_the_two_ring_context

set_option autoImplicit false

namespace Seeker.Prediction312
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)

/-- The two native feedback cells and all sixteen gates. Grid equality is unnecessary. -/
theorem contexts {x y : Room} (h : ∀ j, value (x.2.2 j) = value (y.2.2 j)) :
    context89 x.2 = context89 y.2 := by
  have a : readsCell (firstOf x.2) = readsCell (firstOf y.2) :=
    Prod.ext (h 0) (funext fun k => h ⟨k.succ.val,by change k.succ.val < 18; omega⟩)
  have b : readsCell (secondOf x.2) = readsCell (secondOf y.2) :=
    Prod.ext (h 9) (funext fun k => h ⟨k.succ.val+9,by change k.succ.val+9 < 18; omega⟩)
  unfold context89
  rw [a,b]

theorem extend {C : NNReal} {x y : Room} {w v : Word Fr gTwo gTwo}
    (e : remaining C x w = remaining C y v) (u : Word Fr gTwo gTwo) :
    remaining C x (w.append u) = remaining C y (v.append u) :=
  one_residual_stays_one_after_any_further_word step resource calibration (cap C) x y w v e u

/-- The offer for admission is at the original launch, and carries its complete bill. -/
theorem follow {C : NNReal} {x y : Room} {w v : Word Fr gTwo gTwo}
    (e : remaining C x w = remaining C y v)
    (ka : keys ⊆ charge w) (kb : keys ⊆ charge v)
    (u : Word Fr gTwo gTwo) {s : Room}
    (a : Executes step (w.append u) x s)
    (ad : InClass C gTwo x ⟨gTwo,w.append u⟩) :
    InClass C gTwo y ⟨gTwo,v.append u⟩ ∧
    ∃ t, Executes step (v.append u) y t ∧ context89 s.2 = context89 t.2 ∧
      (∀ j, charge ((w.append u).append (cellTest90 j)) = charge (w.append u) ∧
        charge ((v.append u).append (cellTest90 j)) = charge (v.append u)) := by
  have bd : InClass C gTwo y ⟨gTwo,v.append u⟩ :=
    (Iff.of_eq (congrFun e ⟨gTwo,u⟩)).mp ad
  obtain ⟨t,b⟩ := bd.1
  have ka' : keys ⊆ charge (w.append u) := by
    rw [charge_append]
    exact Finset.Subset.trans ka Finset.subset_union_left
  have kb' : keys ⊆ charge (v.append u) := by
    rw [charge_append]
    exact Finset.Subset.trans kb Finset.subset_union_left
  refine ⟨bd,t,b,contexts (allCells (extend e u) a b ad bd ka' kb'),?_⟩
  exact fun j => ⟨(atCut a ad ka' j).2,(atCut b bd kb' j).2⟩

end Seeker.Prediction312
