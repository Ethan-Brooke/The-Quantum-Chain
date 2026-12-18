/-
APF Foundation Ledger — private research, Seeker 279
name: APFSeeker_neither_order_must_return_and_keeping_the_paid_answer_would_force_a_distinct_way_if_all_else_returns
title: Both orders can retain a changed source and preserving one old answer would require a different way if everything else returns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 278 and the original joined world, wires, held pair and clock laps on master d43787a4.
statement: Both orders can retain a changed source and preserving one old answer would require a different way if everything else returns. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_orders_return_to_one_literal_source_and_one_whole_future_on_the_original_B06_trial

set_option autoImplicit false

namespace Seeker.Source279

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v w : LocalWord} {x y s : Room}

/-- The unmodified choices have the same moving field as the reference but
    neither brings the source back, even at the level of paid futures. -/
theorem neither (h : served C hr b w s (0,0)) (n : ℕ) :
    (leftEnd s n).2 ≠ s.2 ∧ (rightEnd s n).2 ≠ s.2 ∧
    residual C (leftEnd s n) ≠ residual C (room101 n s) ∧
    residual C (rightEnd s n) ≠ residual C (room101 n s) := by
  have d : Distinction C hr b (leftWord w n) (rightWord w n) (leftEnd s n) (rightEnd s n) :=
    Way278.orders h n
  have ref := Way278.flyPaid h n
  have l : residual C (leftEnd s n) ≠ residual C (room101 n s) := by
    intro same
    have ne : spin (jPhase (0,0)) ≠ (0,0) := by decide
    exact ne (Frame194.recover d.1 ref same)
  have r : residual C (rightEnd s n) ≠ residual C (room101 n s) := by
    intro same
    have ne : jPhase (spin (0,0)) ≠ (0,0) := by decide
    exact ne (Frame194.recover d.2.1 ref same)
  have grid : (leftEnd s n).1 = (room101 n s).1 :=
    Way278.flightEq (mirror (jRoom s)) s (Eq.refl s.1) n
  exact ⟨fun e => l (congrArg (residual C) (Prod.ext grid e)),
    fun e => r (congrArg (residual C) (Prod.ext (d.2.2.1.symm.trans grid) e)),l,r⟩

/-- A single old question suffices. The two answer correspondences and the
    common remainder are hypotheses, exposed separately from the conclusion. -/
theorem oneQuestion {A B : Type*} (D : Distinction C hr b u v x y)
    (l r : A × B) (same : l.2 = r.2) (ask : A × B → Prop)
    (yes : ask l ↔ InClass C gTwo (launch b) ⟨gTwo,offer u⟩)
    (no : ask r ↔ InClass C gTwo (launch b) ⟨gTwo,offer v⟩) : l.1 ≠ r.1 :=
  fun eq => Way278.necessary D l r ask yes no (Prod.ext eq same)

/-- Conversely, retaining this answer by a common native operation requires
    the mark memories to remain different, even for a whole-state decoder. -/
theorem memoryRequired (D : Distinction C hr b u v x y)
    {g : Ctx} (p : Word Fr gTwo g) {l r : St g}
    (a : Executes step p x l) (c : Executes step p y r) (ask : St g → Prop)
    (yes : ask l ↔ InClass C gTwo (launch b) ⟨gTwo,offer u⟩)
    (no : ask r ↔ InClass C gTwo (launch b) ⟨gTwo,offer v⟩) : l.2 ≠ r.2 :=
  fun eq => Way278.necessary D l r ask yes no (merged D p a c eq).1

end Seeker.Source279
