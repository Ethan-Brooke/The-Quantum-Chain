/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_the_three_joint_answers_suffice_for_the_whole_original_preparation_family
title: The unseen fourth phase and both companion preparations follow from the three probes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: The unseen fourth phase and both companion preparations follow from the three probes. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_any_way_permutation_compatible_with_the_three_joint_readings_preserves_both_opposites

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

private theorem oppositeAtom (w : W) : atom (oppN w) = -atom w := by
  funext i
  change (if w.1 = i then signs94 (rev w.2) else 0) = -atom w i
  rw [atom]
  split
  · exact (by decide : ∀ d : D, signs94 (rev d) = -signs94 d) _
  · exact (neg_zero : -(0 : GaussianInt) = 0).symm

theorem fourth (p : Move) (h : three p) : probe p south = probe p north := by
  unfold probe joint
  apply (jtSum_eq_iff _ _).mpr
  refine ⟨-1,?_⟩
  simp only [List.sum_singleton,Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul]
  have h1 : atom (p (0,south)) = -atom (p (0,north)) :=
    (congrArg atom (necessity p h (0,north))).trans (oppositeAtom _)
  have h2 : atom (p (1,south)) = -atom (p (1,north)) :=
    (congrArg atom (necessity p h (1,north))).trans (oppositeAtom _)
  have h3 : atom (p (1,east)) = -atom (p (1,west)) :=
    (congrArg atom (necessity p h (1,west))).trans (oppositeAtom _)
  rw [four,four,show J north = west from rfl,show J south = east from rfl,h1,h2,h3]
  simp only [add_neg_cancel,zero_add,neg_add]

end Seeker.Joint306
