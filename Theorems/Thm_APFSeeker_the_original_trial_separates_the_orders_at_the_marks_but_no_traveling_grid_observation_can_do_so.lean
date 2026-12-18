/-
APF Foundation Ledger — private research, Seeker 278
name: APFSeeker_the_original_trial_separates_the_orders_at_the_marks_but_no_traveling_grid_observation_can_do_so
title: The original trial has two separated orders on a common traveling grid and neither can realize the exact one ring match
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and the original joined world, held pair and clock laps on master d43787a4.
statement: The original trial has two separated orders on a common traveling grid and neither can realize the exact one ring match. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_common_grid_of_both_orders_reaches_the_extreme_of_every_aligned_flight
import Theorems.Thm_APFSeeker_the_served_factor_of_four_survives_every_word_and_excludes_the_one_ring_match

set_option autoImplicit false

namespace Seeker.Way278

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open Seeker.Radius102 (sharp visible)
open APFSib.MobiusOccupant.InStep (InStepOne)
open APFPaper6.TurnRule3
open Seeker.Pair083 (named83)

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}

/-- No carrier type, linearity, Gaussian coordinate or P9 is needed. A model
    reproducing this single test would have to separate these two states. -/
theorem necessary {A : Type*} (D : Distinction C hr b u v x y)
    (a a' : A) (test : A → Prop)
    (left : test a ↔ InClass C gTwo (launch b) ⟨gTwo,offer u⟩)
    (right : test a' ↔ InClass C gTwo (launch b) ⟨gTwo,offer v⟩) :
    a ≠ a' := by
  intro e
  have yes := left.mpr D.2.2.2.1.2.1
  rw [e] at yes
  exact D.2.2.2.2.1 (right.mp yes)

/-- Even looking at both complete traveling fields and the full grid book after
    any one common executing word cannot implement the mark question. -/
theorem noDecoder (D : Distinction C hr b u v x y)
    {g : Ctx} (p : Word Fr gTwo g) {z z' : St g}
    (l : Executes step p x z) (r : Executes step p y z') (test : TiedGrid.St → Prop) :
    ¬ ((test z.1 ↔ InClass C gTwo (launch b) ⟨gTwo,offer u⟩) ∧
       (test z'.1 ↔ InClass C gTwo (launch b) ⟨gTwo,offer v⟩)) := by
  rintro ⟨a,a'⟩
  exact necessary D _ _ test a a' (common p D.2.2.1 l r)

/-- Any later execution, including a separately chosen itinerary. -/
theorem beyond {s : Room} (e : s.1 = home.1) (n : ℕ)
    {g : GCtx} (w : Word Fr gTwo (g,gTwo.2)) {z : St (g,gTwo.2)}
    (ok : Executes step w (room101 n s) z) (p q : V3) : ¬ InStepOne g p q z :=
  afterService named83 (e.trans homeGrid) ((laps101 n).append w)
    ((executes_append step _ _ _ _).mpr ⟨_,lapRun101 n s,ok⟩) p q

/-- One common calibration before the choice of order or flight length. Each
    prescription is an alternative from that cut. No successful negative read. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    ∃ d : LocalWord, ∃ s : Room,
      let w := (startLeg 0 0).append d
      served C hr b w s (0,0) ∧ s.1 = home.1 ∧
      ∀ n : ℕ,
        let l := room101 n (mirror (jRoom s))
        let r := room101 n (jRoom (mirror s))
        Distinction C hr b (((jPath w).append mirrorWord).append (laps101 n))
          ((jPath (w.append mirrorWord)).append (laps101 n)) l r ∧
        sharp l.1.2 (3*(n:ℤ)) ∧ (0 < n → visible l.1.2 (3*(n:ℤ))) ∧
        (∀ p q : V3, ¬ InStepOne (0,0) p q l ∧ ¬ InStepOne (0,0) p q r) := by
  obtain ⟨_,base⟩ := originalPair C hc hr
  obtain ⟨first,h⟩ := base b
  obtain ⟨d,s,paid,e⟩ := calibrate h
  refine ⟨first,d,s,paid,e,fun n => ?_⟩
  have el : (mirror (jRoom s)).1 = home.1 := e
  have er : (jRoom (mirror s)).1 = home.1 := e
  have f := front first el n
  exact ⟨orders paid n,f.1,f.2,fun p q =>
    ⟨afterService named83 (el.trans homeGrid) _ (lapRun101 n _) p q,
      afterService named83 (er.trans homeGrid) _ (lapRun101 n _) p q⟩⟩

end Seeker.Way278
