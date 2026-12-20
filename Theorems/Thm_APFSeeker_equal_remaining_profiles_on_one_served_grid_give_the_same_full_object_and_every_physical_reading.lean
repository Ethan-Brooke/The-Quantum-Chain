/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_equal_remaining_profiles_on_one_served_grid_give_the_same_full_object_and_every_physical_reading
title: On the same grid and book the spent comparison gives the same original B01 object and physical laws
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: On the same grid and book the spent comparison gives the same original B01 object and physical laws. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_full_history_predictor_fixes_the_two_original_ring_contexts_after_every_common_paid_return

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

/-- Recover all the information needed for the full original profile, including listed cells.
The guard paid retains the full task, execution and the prefix charge on both sides. -/
theorem lift {C : NNReal} {hr : Respects C} {x y s t : Room}
    {w v : Word Fr gTwo gTwo} (p : paid C hr x w s) (q : paid C hr y v t)
    (grid : s.1 = t.1) (e : remaining C x w = remaining C y v) :
    ReturnTest.agrees (g := gTwo) s t ∧ InClass C gTwo s = InClass C gTwo t := by
  have ok : ReturnTest.agrees (g := gTwo) s t :=
    ⟨grid,fun i => (p.2.2.1.2.1 i).trans (q.2.2.1.2.1 i).symm,
      allCells e p.1 q.1 p.2.1 q.2.1 (by rw [p.2.2.2.1]) (by rw [q.2.2.2.1])⟩
  exact ⟨ok,ReturnTest.agree_gives_same_profile C s t ok⟩

/-- A fixed experiment can include a further operation. Its physical graph is read
on the original object. Availability is still tested on the two complete histories. -/
theorem full {C : NNReal} {hr : Respects C} {x y s t : Room}
    {w v : Word Fr gTwo gTwo} (p : paid C hr x w s) (q : paid C hr y v t)
    (grid : s.1 = t.1) (e : remaining C x w = remaining C y v)
    {F R O A Q : Type} {truth : F → Room → Prop} {readout : R → Room → Prop}
    {result : O → Room → Prop} {admission : A → Room → Prop}
    (h : APF_B01_DeclaredInput (InClass C gTwo) truth readout result admission)
    (law : Room → Q → Option ℝ) (graph : ∀ a b, ∃ f, ∀ r, truth f r ↔ law r a = some b) :
    law s = law t ∧ ∀ (k : Ctx) (u : Word Fr gTwo k),
      (InClass C gTwo x ⟨k,w.append u⟩ ↔ InClass C gTwo y ⟨k,v.append u⟩) ∧
      (InClass C gTwo x ⟨k,w.append u⟩ ↔
        (∃ z, Executes step u s z) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) ∧
      (InClass C gTwo y ⟨k,v.append u⟩ ↔
        (∃ z, Executes step u t z) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo) :=
  ⟨physical h law graph (lift p q grid e).2,fun k u =>
    ⟨Iff.of_eq (congrFun e ⟨k,u⟩),p.2.2.2.2.2 u,q.2.2.2.2.2 u⟩⟩

end Seeker.Prediction312
