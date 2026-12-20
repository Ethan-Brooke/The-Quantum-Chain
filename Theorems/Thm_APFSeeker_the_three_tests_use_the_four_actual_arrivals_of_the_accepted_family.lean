/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_the_three_tests_use_the_four_actual_arrivals_of_the_accepted_family
title: The exposed four ways are exactly the tally of each tested original family
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: The exposed four ways are exactly the tally of each tested original family. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThreeJointReadingsOfPermutedWaysOnTheOriginalReceiver

set_option autoImplicit false

namespace Seeker.Joint306
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Ports094 (signs94)
open Seeker.Groups097 (entry97 group97 family97)
open Seeker.Kin097 (testedAt97)
open Seeker.Dispatch (keys Room)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97)
open Seeker.HeldEnd097 (sourceFamily97 reading97)
open Seeker.Builder515 (rep97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

private theorem northTally (y : D) :
    tally north y = (fun w : W => if (0,north) = w then (1 : ℤ) else 0) + (fun w : W => if (0,south) = w then (1 : ℤ) else 0) + (fun w : W => if (1,y) = w then (1 : ℤ) else 0) + (fun w : W => if (1,J y) = w then (1 : ℤ) else 0) := by
  unfold tally
  rw [Kin097.testedList97]
  funext ⟨i,x,z⟩
  simp only [tallyN,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Pi.add_apply]
  rcases y with ⟨_ | _, _ | _⟩ <;> fin_cases i <;> cases x <;> cases z <;> rfl

private theorem oneBead (p : Move) (u : W) :
    numN (push p (fun w : W => if u = w then (1 : ℤ) else 0)) = atom (p u) := by
  funext i
  have e : ∀ v, push p (fun w : W => if u = w then (1 : ℤ) else 0) v = if p u = v then 1 else 0 := by
    intro v
    simp [push,Equiv.eq_symm_apply]
  simp only [numN,e,atom]
  rcases h : p u with ⟨j,d⟩
  by_cases hij : j = i
  · subst j
    simp [signs94]
  · simp [hij]

private theorem together (p : Move) (t s : W → ℤ) :
    numN (push p (t + s)) = numN (push p t) + numN (push p s) := by
  funext i
  simp only [numN,push,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]

theorem four (p : Move) (y : D) :
    image p north y = atom (p (0,north)) + atom (p (0,south)) +
       atom (p (1,y)) + atom (p (1,J y)) := by
  unfold image
  rw [northTally,together,together,together,oneBead,oneBead,oneBead,oneBead]

theorem phase (p : Move) (y z : D) (h : probe p y = probe p z) :
    ∃ u : GaussianIntˣ, u • image p north z = image p north y := by
  obtain ⟨u,hu⟩ := (jtSum_eq_iff _ _).mp h
  exact ⟨u,by simpa only [List.sum_singleton] using hu⟩

end Seeker.Joint306
