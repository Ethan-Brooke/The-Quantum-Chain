/-
APF Foundation Ledger — private research, Seeker 238
name: APFSeeker_preserving_even_the_ties_with_the_reference_in_both_orders_selects_the_product
title: For two independent response choices even preserving ties with one reference selects the product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 237.
statement: For two independent response choices even preserving ties with one reference selects the product.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_same_paid_recorder_reads_both_orders_and_cannot_by_itself_certify_the_traveling_amplitude

set_option autoImplicit false

namespace Seeker.Dual238

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)
open Seeker.Link237
open APFPaper6.TwoWaysGrid (JField tickSecond)

/-- Swap the roles of payload and receiving setting. Compare only to the
origin run. The receiving command at the origin makes zero turns. -/
theorem oneReference {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (h : initial s) (k j : Fin 2) (ne : k ≠ j)
    (b : Signs) (e f : Bool) :
    (amplitude (landed k j origin b e s) = amplitude (sent s) ↔
      amplitude (landed j k b origin f s) = amplitude (sent s)) ↔
      (if e then b else origin) = b := by
  have base : amplitude (sent s) = (⟨0,4⟩ : GaussianInt) := h.2.2
  rw [(secondLeg p h k j ne origin b e).2.2.2.2.2,
    (secondLeg p h j k (Ne.symm ne) b origin f).2.2.2.2.2,base]
  simp only [ite_self]
  rcases b with ⟨u,v⟩
  cases u <;> cases v <;> cases e <;> decide

theorem referenceSelects {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) (h : initial s)
    (k j : Fin 2) (ne : k ≠ j) (choose : Signs → Bool) (f : Bool) :
    (∀ b, amplitude (landed k j origin b (choose b) s) = amplitude (sent s) ↔
      amplitude (landed j k b origin f s) = amplitude (sent s)) ↔
    ∀ a b, amplitude (landed k j a b (choose b) s) = 2 * result false a b := by
  constructor
  · intro ref a b
    have r := (oneReference p h k j ne b (choose b) f).mp (ref b)
    rw [(secondLeg p h k j ne a b (choose b)).2.2.2.2.2,r,oriented]
    change _ = 2 * (localNumber b * localNumber a)
    ring
  · intro all b
    have q : amplitude (landed j k b origin f s) = 2 * result false origin b := by
      rw [(secondLeg p h j k (Ne.symm ne) b origin f).2.2.2.2.2,ite_self,oriented]
      exact mul_assoc _ _ _
    rw [all,q]

theorem switchForced {C : NNReal} {hr : Respects C} {x s : Room}
    {w : Word Fr gTwo gTwo} (p : paid C hr x w s) (h : initial s)
    (k j : Fin 2) (ne : k ≠ j) (choose : Signs → Bool) (f : Bool) :
    (∀ b, amplitude (landed k j origin b (choose b) s) = amplitude (sent s) ↔
      amplitude (landed j k b origin f s) = amplitude (sent s)) ↔
      ∀ b, b ≠ origin → choose b = true := by
  simp only [oneReference p h k j ne]
  constructor
  · intro test b hb
    cases e : choose b with
    | true => rfl
    | false =>
      have r := test b
      rw [e] at r
      exact (hb r.symm).elim
  · intro q b
    by_cases eq : b = origin
    · rw [eq,ite_self]
    · rw [q b eq]
      rfl

end Seeker.Dual238
