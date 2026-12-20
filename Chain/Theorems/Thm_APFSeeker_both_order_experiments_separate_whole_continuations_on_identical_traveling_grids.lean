/-
APF Foundation Ledger — private research, Seeker 278
name: APFSeeker_both_order_experiments_separate_whole_continuations_on_identical_traveling_grids
title: Both order comparisons separate the complete paid futures on identical fields at every aligned flight length
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and the original joined world, held pair and clock laps on master d43787a4.
statement: Both order comparisons separate the complete paid futures on identical fields at every aligned flight length. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_trial_separates_the_orders_at_the_marks_but_no_traveling_grid_observation_can_do_so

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w u v : LocalWord} {s x y : Room} {a : Pair}

/-- B01 has a difference to preserve at the complete receiver. -/
theorem receiver (D : Distinction C hr b u v x y) : residual C x ≠ residual C y := by
  intro e
  have neq : spin (jPhase (0,0)) ≠ jPhase (spin (0,0)) := by decide
  exact neq (Frame194.recover D.1 D.2.1 e)

theorem frameGrid (s : Room) (n : ℕ) : (mirror^[n] s).1 = s.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih

theorem jGrid (s : Room) : (jRoom s).1 = s.1 := Eq.refl s.1

theorem iGrid (s : Room) : (iRoom s).1 = s.1 := by
  have mg (u : Room) : (mirror u).1 = u.1 := Eq.refl u.1
  rw [iRoom,mg,jGrid,frameGrid]

theorem axesGrid (s : Room) : (iRoom (jRoom s)).1 = (jRoom (iRoom s)).1 :=
  by rw [iGrid,jGrid,jGrid,iGrid]

/-- The earlier J,I experiment also works for every held phase, without
    calibration. This compares whole paid futures, even at nonzero depth. -/
theorem axes (h : served C hr b w s a) (n : ℕ) :
    let x := room101 n (iRoom (jRoom s))
    let y := room101 n (jRoom (iRoom s))
    let u := (iPath (jPath w)).append (laps101 n)
    let v := (jPath (iPath w)).append (laps101 n)
    served C hr b u x (iPhase (jPhase a)) ∧ served C hr b v y (jPhase (iPhase a)) ∧
    x.1 = y.1 ∧ residual C x ≠ residual C y ∧
    (InClass C gTwo (launch b) ⟨gTwo,offer u⟩ ↔ ¬InClass C gTwo (launch b) ⟨gTwo,offer v⟩) ∧
    charge (offer u) = keys ∧ charge (offer v) = keys ∧
    (Complete C hr b (offer u) x ∨ Complete C hr b (offer v) y) := by
  have l := flyPaid (iPaid (jPaid h)) n
  have r := flyPaid (jPaid (iPaid h)) n
  obtain ⟨hl,pl,cl⟩ := fixedRead l
  obtain ⟨hr',pr,cr⟩ := fixedRead r
  refine ⟨l,r,flightEq _ _ (axesGrid s) n,?_,(hl.trans (Axes277.opposite a)).trans (not_congr hr'.symm),
    cl,cr,?_⟩
  · intro eq
    have e := Frame194.recover l r eq
    have no := Axes277.opposite a
    rw [e] at no
    exact (iff_not_self no)
  · by_cases z : opens (jPhase (iPhase a))
    · exact Or.inr (pr z)
    · exact Or.inl (pl ((Axes277.opposite a).mpr z))

end Seeker.Way278
