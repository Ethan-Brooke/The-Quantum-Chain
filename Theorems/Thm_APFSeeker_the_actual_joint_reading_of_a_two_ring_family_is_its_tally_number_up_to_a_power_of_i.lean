/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_the_actual_joint_reading_of_a_two_ring_family_is_its_tally_number_up_to_a_power_of_i
title: The canonical reading of any two-ring family is its tally number up to a power of i
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: The canonical reading of any two-ring family is its tally number up to a power of i. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_halves_of_joint_retention_hold_through_the_nontrivial_exchange_on_current_presentations

set_option autoImplicit false

namespace Seeker.Receiver311
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Trial150 (LocalWord)
open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Persistence307 (paid finish)
open APFOccupant.Retains507 APFSib.ScopeSteps
open Seeker.HeldEnd097 (reading97)
open Seeker.Families090 (cellTest90)

theorem phase (u : GaussianIntˣ) : ∃ k : Nat, k < 4 ∧
    (u : GaussianInt) = (⟨0,1⟩ : GaussianInt) ^ k := by
  have h := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) (u : GaussianInt)).mpr u.isUnit
  generalize (u : GaussianInt) = x at h ⊢
  obtain ⟨a,b⟩ := x
  change a * a - (-1) * b * b = 1 at h
  have l : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg b,mul_self_nonneg (a-1),mul_self_nonneg (a+1)]
  have r : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg a,mul_self_nonneg (b-1),mul_self_nonneg (b+1)]
  have ac : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have bc : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ac with rfl|rfl|rfl <;> rcases bc with rfl|rfl|rfl <;>
    first | exact absurd h (by decide) | exact ⟨0,by decide,by decide⟩
          | exact ⟨1,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩
          | exact ⟨3,by decide,by decide⟩

theorem jointPhase (f g : FamilyN 2) :
    reading97 f = reading97 g ↔
      ∃ k : Nat, numN (tallyN g) = fun j => (⟨0,1⟩ : GaussianInt) ^ k * numN (tallyN f) j := by
  rw [Numbers098.familySum98,Numbers098.familySum98,eq_comm (a := reading97 f)]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (jtSum_eq_iff _ _).mp h
    obtain ⟨k,_,hk⟩ := phase u
    refine ⟨k,?_⟩
    rw [← hu]
    funext j
    rw [units_smul_apply,hk]
  · rintro ⟨k,h⟩
    let i : GaussianIntˣ := ⟨⟨0,1⟩,⟨0,-1⟩,by decide,by decide⟩
    apply (jtSum_eq_iff _ _).mpr
    refine ⟨i^k,?_⟩
    funext j
    rw [units_smul_apply,Units.val_pow_eq_pow_val]
    exact (congrFun h j).symm

end Seeker.Receiver311
