/-
APF Foundation Ledger — private research, Seeker 277
name: APFSeeker_two_orders_of_the_frame_and_heading_separate_even_under_the_two_part_relay_reading
title: The same paid probe and a separate supplied two part relay distinguish the order of frame and heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, rows 1031, 1796 to 1801, 2628 and 2990, Sib's covariance packet 175b0482.
statement: The same paid probe and a separate supplied two part relay distinguish the order of frame and heading. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_served_pair_realises_the_frame_outside_the_eight_and_the_three_heading_axes
import Definitions.Def_APFTwoG_MarkAndMakingOnTheTwoGaussianNumber

set_option autoImplicit false

namespace Seeker.Axes277

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194

open APFTwoG (NumG)
open APFTwoG.MarkWorld (SideOpen relay)
open APFPaper6.TurnRule3 (Num4)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

/-- A finite calibration before either order. The phases precede the schedule choice. -/
theorem atZero (h : served C hr b w s a) :
    ∃ v t, served C hr b v t (0,0) := by
  have moveLeft {u : LocalWord} {y : Room} {p q : Fin 4} (e : served C hr b u y (p,q)) :
      ∃ u' y', served C hr b u' y' (0,q) := by
    fin_cases p
    · exact ⟨_,_,e⟩
    · exact ⟨_,_,firstPaid (firstPaid (firstPaid e))⟩
    · exact ⟨_,_,firstPaid (firstPaid e)⟩
    · exact ⟨_,_,firstPaid e⟩
  rcases a with ⟨p,q⟩
  obtain ⟨v,t,e⟩ := moveLeft h
  fin_cases q
  · exact ⟨_,_,e⟩
  · exact ⟨_,_,secondPaid (secondPaid (secondPaid e))⟩
  · exact ⟨_,_,secondPaid (secondPaid e)⟩
  · exact ⟨_,_,secondPaid e⟩

/-- This is a numerical comparison at the two reached readings. It supplies no loading operation. -/
theorem compareRelay {x y : Room}
    (hx : paired x (spin (jPhase (0,0)))) (hy : paired y (jPhase (spin (0,0)))) :
    let readG := fun q : Num4 => (⟨q.r,q.x,q.y,q.z⟩ : NumG)
    let l := relay (readG (reading x))
    let r := relay (readG (reading y))
    SideOpen true l ∧ ¬SideOpen false l ∧ ¬SideOpen true r ∧ SideOpen false r := by
  rw [readAt x _ hx, readAt y _ hy]
  simp only [SideOpen]
  decide +kernel

/-- The paid B06 experiment, with the numerical comparison on exactly those endpoints. -/
theorem parallelTest (h : served C hr b w s (0,0)) :
    let x := mirror (jRoom s)
    let y := jRoom (mirror s)
    let u := (jPath w).append mirrorWord
    let v := jPath (w.append mirrorWord)
    let readG := fun q : Num4 => (⟨q.r,q.x,q.y,q.z⟩ : NumG)
    served C hr b u x (spin (jPhase (0,0))) ∧
    served C hr b v y (jPhase (spin (0,0))) ∧
    Complete C hr b (offer u) x ∧ ¬InClass C gTwo (launch b) ⟨gTwo,offer v⟩ ∧
    charge (offer v) = keys ∧
    SideOpen true (relay (readG (reading x))) ∧ ¬SideOpen false (relay (readG (reading x))) ∧
    ¬SideOpen true (relay (readG (reading y))) ∧ SideOpen false (relay (readG (reading y))) := by
  have l := mirrorPaid (jPaid h)
  have r := jPaid (mirrorPaid h)
  have pos : opens (spin (jPhase (0,0))) := rfl
  have neg : ¬ opens (jPhase (spin (0,0))) := Bool.false_ne_true
  exact ⟨l,r,(fixedRead l).2.1 pos, fun e => neg ((fixedRead r).1.mp e), (fixedRead r).2.2,
    compareRelay l.2.2 r.2.2⟩

/-- No one-coordinate simulation preserving the actual admission of the fixed read. -/
theorem noScalarFrame (h : served C hr b w s (0,0))
    (x : ℤ × ℤ) (f g : ℤ × ℤ →+ ℤ × ℤ)
    (hf : ∀ u : ℤ × ℤ, f (-u.2, u.1) = (-(f u).2, (f u).1))
    (hg : ∀ u : ℤ × ℤ, g (-u.2, u.1) = (-(g u).2, (g u).1))
    (read : ℤ × ℤ → Prop) :
    ¬ ((read (f (g x)) ↔ InClass C gTwo (launch b) ⟨gTwo,offer ((jPath w).append mirrorWord)⟩) ∧
       (read (g (f x)) ↔ InClass C gTwo (launch b) ⟨gTwo,offer (jPath (w.append mirrorWord))⟩)) := by
  obtain ⟨_,_,ok,no,_⟩ := parallelTest h
  rintro ⟨l,r⟩
  have yes := l.mpr ok.2.1
  rw [APFSib.WhyTwoParts.on_one_gaussian_number_two_maps_that_keep_the_knock_commute f g hf hg x] at yes
  exact no (r.mp yes)

end Seeker.Axes277
