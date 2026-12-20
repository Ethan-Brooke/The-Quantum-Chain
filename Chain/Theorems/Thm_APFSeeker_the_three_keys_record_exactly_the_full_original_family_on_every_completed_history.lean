/-
APF Foundation Ledger — private research, Seeker 300
name: APFSeeker_the_three_keys_record_exactly_the_full_original_family_on_every_completed_history
title: The three keys record exactly the full original family on every completed history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master f8615fb0 and Seeker 299.
statement: Identify the readings of the three original records in the native task type after any Complete history.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_listed_record_class_agrees_and_the_earlier_books_protect_only_their_own_readings

set_option autoImplicit false

namespace Seeker.Record300
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

variable {C : NNReal} {n : Fin 4}

open APFOne.TicksBeforePair (site)

theorem exactlyHeld (d : APFOne.Dist gTwo) :
    (∃ r ∈ keys, Reads gTwo r d.val) ↔ d ∈ heldTwo site := by
  rw [Dispatch.keys,ServingMotion.original_records]
  constructor
  · rintro ⟨r,mem,rd⟩
    rcases Finset.mem_union.mp mem with grid | places
    · obtain ⟨k,q,rfl⟩ := Finset.mem_map.mp grid
      obtain rfl := Finset.mem_singleton.mp q
      have eq : d = dGridTwo site :=
        Subtype.ext (a_record_reads_one_distinction gTwo _ _ _ rd
          (the_pairs_record_reads_dGridTwo site))
      rw [eq]
      exact Finset.mem_insert_self _ _
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp places
      have eq : d = dMarksTwo i :=
        Subtype.ext (a_record_reads_one_distinction gTwo _ _ _ rd
          (the_places_record_reads_dMarksTwo i))
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩)
  · intro mem
    rcases Finset.mem_insert.mp mem with rfl | p
    · exact ⟨_, Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨_,Finset.mem_singleton_self _,rfl⟩),the_pairs_record_reads_dGridTwo site⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp p
      exact ⟨_, Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨i,Finset.mem_univ _,rfl⟩),the_places_record_reads_dMarksTwo i⟩

/-- This uses exactly the source relation on the actual B01 quotient
    tasks. The earlier history may include successful cell tests. -/
theorem receipt (C : NNReal) (hr : Respects C) (b : Bool)
    (p : LocalWord) (x : Room) (done : Complete C hr b p x)
    (t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo)) :
    APFB06.RecordedBy (Record := Rec) step resource calibration (cap C)
      (Retarget.domain C hr) protocols
      (fun g q s d => suff g q s (Retarget.tasks C hr g d)) gTwo (charge p) t ↔
    t ∈ (alignTwo C hr site).carried := by
  rw [recordedIff,done.2.2.2.1,exactlyHeld]
  change _ ↔ t ∈ (heldTwo site).map (Retarget.tasks C hr gTwo).symm.toEmbedding
  constructor
  · intro d
    exact Finset.mem_map.mpr ⟨_,d,(Retarget.tasks C hr gTwo).symm_apply_apply t⟩
  · intro mem
    obtain ⟨d,e,rfl⟩ := Finset.mem_map.mp mem
    exact ((Retarget.tasks C hr gTwo).apply_symm_apply d).symm ▸ e

theorem recordedTrue (C : NNReal) (hr : Respects C) (b : Bool)
    (p : LocalWord) (x : Room) (done : Complete C hr b p x)
    (t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo))
    (seen : APFB06.RecordedBy (Record := Rec) step resource calibration (cap C)
      (Retarget.domain C hr) protocols
      (fun g q s d => suff g q s (Retarget.tasks C hr g d)) gTwo (charge p) t) :
    t.val (APFB01.physicalClass (InClass C gTwo) x) = true :=
  done.2.2.1 t ((receipt C hr b p x done t).mp seen)

end Seeker.Record300
