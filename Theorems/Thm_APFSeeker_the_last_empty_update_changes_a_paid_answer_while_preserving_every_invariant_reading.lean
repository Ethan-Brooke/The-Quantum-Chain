/-
APF Foundation Ledger — private research, Seeker 299
name: APFSeeker_the_last_empty_update_changes_a_paid_answer_while_preserving_every_invariant_reading
title: The last empty update changes a paid answer while preserving every invariant reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 10 v1.26, master f8615fb0, rows 1708, 1722, 1726–29, 3360–62, Sib 605, Auditor 219 and Seeker 298.
statement: There is a single consecutive, executable step with an empty standalone kept set and unequal continuation profiles. No reading preserved by all such steps determines the whole paid future here.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_turn_separates_identical_listed_readings_until_the_next_update_closes_the_window

set_option autoImplicit false

namespace Seeker.Timing299

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached atPhase)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open APFSib.E4Ring (ofCode rawMarks37)
open APFSib.Predictor (SameFuture)

variable {C : NNReal} {n : Fin 4}

theorem lowEmpty : charge (command 0) = ∅ := by
  change keptFrag gTwo gTwo gTwo (Split150.tick 0) ∪ ∅ = ∅
  rw [Split150.keptTick,Finset.empty_union]

theorem emptyContact (k : ℕ) : charge (commands (intervene k)) = ∅ := by
  have low : charge (commands (List.replicate k 0)) = ∅ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,commands,charge_append,lowEmpty,ih,Finset.empty_union]
  have t : charge (command 2) = ∅ := by
    change keptFrag gTwo gTwo gTwo Origin188.turn ∪ ∅ = ∅
    rw [turnKeys,Finset.empty_union]
  rw [intervene,commands,charge_append,t,low,Finset.empty_union]

/-- These are consecutive actual states of the very same service.
    The low command itself keeps the empty set even considered alone. -/
theorem lastStep (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    let x := room n (returning 3)
    let y := room n (returning 4)
    let p := prefixAt n (returning 3)
    Complete C hr b p x ∧
    charge (command 0) = ∅ ∧ Executes step (command 0) x y ∧
    InClass C gTwo x ⟨gTwo,command 0⟩ ∧
    Complete C hr b (p.append (command 0)) y ∧
    SignInputs.listed x = SignInputs.listed y ∧
    InClass C gTwo x ≠ InClass C gTwo y ∧
    Cells151.residual C x ≠ Cells151.residual C y := by
  let x := room n (returning 3)
  let y := room n (returning 4)
  have p := (physical hc hr b h (returning 3)).1
  have go : Executes step (command 0) x y := (perform x 0).1
  have q := (physical hc hr b h (returning 4)).1
  have paid : InClass C gTwo x ⟨gTwo,command 0⟩ := by
    refine ⟨⟨y,go⟩,?_⟩
    change calibration gTwo (charge (command 0)) ≤ cap C gTwo
    rw [lowEmpty]
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.empty_subset keys)))
      (Profile186.budget C hr b _ _ p)
  obtain ⟨_,_,l,_,_,ne,nr⟩ := (timing hc hr b h).2.1
  exact ⟨p,lowEmpty,go,paid,Time185.addRun C hr b _ _ _ _ p go (perform x 0).2.1
    q.2.2.1,l.symm,Ne.symm ne,Ne.symm nr⟩

/-- The range can be the simultaneous readings of an arbitrary family.
    Invariance is needed only at paid cuts connected by a free word. -/
theorem noInvariant {A : Type*} (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (h : ready n) (R : Room → A)
    (quiet : ∀ (w a : LocalWord) (x y : Room),
      Complete C hr b w x → charge a = ∅ → Executes step a x y →
      InClass C gTwo x ⟨gTwo,a⟩ → Complete C hr b (w.append a) y → R x = R y) :
    ¬ ∀ u v, R (room n u) = R (room n v) →
      Cells151.residual C (room n u) = Cells151.residual C (room n v) := by
  obtain ⟨p,z,r,i,q,_,_,d⟩ := lastStep hc hr b h
  exact fun identify => d (identify _ _ (quiet _ _ _ _ p z r i q))

theorem currentFails (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n) :
    ¬ listedSuffice C n := by
  obtain ⟨_,_,_,_,_,eq,_,d⟩ := lastStep hc hr b h
  exact fun identify => d (identify _ _ eq)

end Seeker.Timing299
