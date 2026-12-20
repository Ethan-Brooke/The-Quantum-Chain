/-
APF Foundation Ledger — private research, Seeker 277
name: APFSeeker_the_served_pair_realises_the_frame_outside_the_eight_and_the_three_heading_axes
title: A single paid sign reads the order of two turns and excludes one additive Gaussian coordinate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, rows 1031, 1796 to 1801, 2628 and 2990, Sib's covariance packet 175b0482.
statement: A single paid sign reads the order of two turns and excludes one additive Gaussian coordinate. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TwoOrderedHeadingsAndOneFixedReadOnTheServedPair
import Theorems.Thm_APFSib_on_one_Gaussian_number_every_turn_that_keeps_the_knock_commutes_two_parts_is_the_least_on_which_the_corner_does_not_and_three_records_hop_by_body_diagonals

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

/-- The frame is the hold (v, i u). Only its action on the phases is inverted. -/
theorem transport :
    ∀ p : Fin 4, ∀ q : Fin 4,
      let x := (p,q)
      spin (spin^[7] x) = x ∧
      spin (jPhase (spin^[7] x)) = iPhase x ∧
      iPhase (jPhase x) = kPhase x ∧
      jPhase (iPhase x) = ((kPhase x).1 + 2, (kPhase x).2 + 2) := by
  decide +kernel

/-- Coordinates (r,x,y,z) read as (r+ix,y+iz). -/
theorem axisReadings :
    ∀ p : Fin 4, ∀ q : Fin 4,
      let a := (p,q)
      let v := vector a
      vector (jPhase a) = ⟨-v.y,-v.z,v.r,v.x⟩ ∧
      vector (iPhase a) = ⟨v.z,-v.y,v.x,-v.r⟩ ∧
      vector (kPhase a) = ⟨v.x,-v.r,-v.z,v.y⟩ := by
  intro p q
  have e : ∀ c : Fin 4,
      let z := fun (i : Fin 4) (j : Fin 8) => APFMark.Inside.signZ (eight i j)
      z (c+2) 3 = -z c 3 ∧ z (c+2) 7 = -z c 7 ∧
      z (c+3) 3 = z c 7 ∧ z (c+3) 7 = -z c 3 ∧
      z (c+1) 3 = -z c 7 ∧ z (c+1) 7 = z c 3 := by decide +kernel
  exact ⟨APFPaper6.TurnRule3.Num4.ext (e q).1 (e q).2.1 rfl rfl,
    APFPaper6.TurnRule3.Num4.ext (e q).2.2.1 (e q).2.2.2.1 (e p).2.2.1 (e p).2.2.2.1,
    APFPaper6.TurnRule3.Num4.ext (e p).2.2.1 (e p).2.2.2.1 (e q).2.2.2.2.1 (e q).2.2.2.2.2⟩

theorem jPaid (h : served C hr b w s a) :
    served C hr b (jPath w) (jRoom s) (jPhase a) := by
  have r := firstPaid (firstPaid (swapPaid h))
  rw [add_assoc] at r
  exact r

theorem iPaid (h : served C hr b w s a) :
    served C hr b (iPath w) (iRoom s) (iPhase a) := by
  have r := mirrorPaid (jPaid (frameRun h 7).1)
  rw [(transport a.1 a.2).2.1] at r
  exact r

theorem opposite (a : Pair) : opens (iPhase (jPhase a)) ↔ ¬opens (jPhase (iPhase a)) := by
  have e : ∀ p : Fin 4, ∀ q : Fin 4,
      eight (iPhase (jPhase (p,q))).1 3 = true ↔
        ¬eight (jPhase (iPhase (p,q))).1 3 = true := by decide +kernel
  exact e a.1 a.2

theorem fixedRead (h : served C hr b w s a) :
    (InClass C gTwo (launch b) ⟨gTwo,offer w⟩ ↔ opens a) ∧
    (opens a → Complete C hr b (offer w) s) ∧ charge (offer w) = keys :=
  testSign h 0 3

/-- Both preparations execute before any read. Only the matching positive probe runs. -/
theorem paidOrders (h : served C hr b w s a) :
    served C hr b (iPath (jPath w)) (iRoom (jRoom s)) (iPhase (jPhase a)) ∧
    served C hr b (jPath (iPath w)) (jRoom (iRoom s)) (jPhase (iPhase a)) ∧
    residual C (iRoom (jRoom s)) ≠ residual C (jRoom (iRoom s)) ∧
    (InClass C gTwo (launch b) ⟨gTwo,offer (iPath (jPath w))⟩ ↔
      ¬InClass C gTwo (launch b) ⟨gTwo,offer (jPath (iPath w))⟩) ∧
    charge (offer (iPath (jPath w))) = keys ∧ charge (offer (jPath (iPath w))) = keys ∧
    (Complete C hr b (offer (iPath (jPath w))) (iRoom (jRoom s)) ∨
      Complete C hr b (offer (jPath (iPath w))) (jRoom (iRoom s))) := by
  have l := iPaid (jPaid h)
  have r := jPaid (iPaid h)
  obtain ⟨hl,pl,cl⟩ := fixedRead l
  obtain ⟨hr',pr,cr⟩ := fixedRead r
  refine ⟨l,r,?_,by rw [hl,hr',opposite],cl,cr,?_⟩
  · intro eq
    have e := recover l r eq
    have no := opposite a
    rw [e] at no
    exact (iff_not_self no)
  · by_cases u : opens (jPhase (iPhase a))
    · exact Or.inr (pr u)
    · exact Or.inl (pl ((opposite a).mpr u))

/-- One common start and one effect. No assumption on how the starting pair is encoded. -/
theorem noScalar (a : Pair) (x : ℤ × ℤ) (f g : ℤ × ℤ →+ ℤ × ℤ)
    (hf : ∀ u : ℤ × ℤ, f (-u.2, u.1) = (-(f u).2, (f u).1))
    (hg : ∀ u : ℤ × ℤ, g (-u.2, u.1) = (-(g u).2, (g u).1))
    (read : ℤ × ℤ → Prop) :
    ¬ ((read (f (g x)) ↔ opens (iPhase (jPhase a))) ∧
       (read (g (f x)) ↔ opens (jPhase (iPhase a)))) := by
  rw [APFSib.WhyTwoParts.on_one_gaussian_number_two_maps_that_keep_the_knock_commute f g hf hg x]
  rintro ⟨l,r⟩
  have n := opposite a
  rw [← l,← r] at n
  exact iff_not_self n

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, ∀ b : Bool,
      let w := startLeg 0 0
      HeldGrid138.OriginalRun C hr b 0 ∧ served C hr b w home a ∧
      served C hr b (iPath (jPath w)) (iRoom (jRoom home)) (iPhase (jPhase a)) ∧
      served C hr b (jPath (iPath w)) (jRoom (iRoom home)) (jPhase (iPhase a)) ∧
      (InClass C gTwo (launch b) ⟨gTwo,offer (iPath (jPath w))⟩ ↔ opens (iPhase (jPhase a))) ∧
      (InClass C gTwo (launch b) ⟨gTwo,offer (jPath (iPath w))⟩ ↔ opens (jPhase (iPhase a))) ∧
      (InClass C gTwo (launch b) ⟨gTwo,offer (iPath (jPath w))⟩ ↔
        ¬InClass C gTwo (launch b) ⟨gTwo,offer (jPath (iPath w))⟩) := by
  obtain ⟨a,base⟩ := originalPair C hc hr
  refine ⟨a,fun b => ?_⟩
  obtain ⟨run,h⟩ := base b
  obtain ⟨l,r,_,e,_⟩ := paidOrders h
  exact ⟨run,h,l,r,(fixedRead l).1,(fixedRead r).1,e⟩

end Seeker.Axes277
