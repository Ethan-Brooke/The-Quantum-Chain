/-
APF Foundation Ledger — private research, Seeker 280
name: APFSeeker_the_installed_K2_reverse_would_preserve_the_old_answer_so_the_empty_wire_is_no_hold
title: The native ledger and the installed K2 reverse suffice for the old paid test and exclude the zero-address merger
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 279 and the original joined world, wires, held pair and clock laps on master 26b12017.
statement: The native ledger and the installed K2 reverse suffice for the old paid test and exclude the zero-address merger. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_reverse_that_fits_would_preserve_the_old_test_on_the_whole_paid_future
import Theorems.Thm_APFSeeker_every_literal_common_return_on_the_two_orders_keeps_both_place_addresses
import Definitions.Def_APFPaper5_K2_HoldWord

set_option autoImplicit false

namespace Seeker.Raw280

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
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

theorem emptyOf (p : LocalWord)
    (freeOf : KeepsNoRecord (Record := Rec) (Frag := Fr)
      (fun g w k => k ∈ resource g w) p) : charge p = ∅ :=
  Finset.eq_empty_of_forall_notMem freeOf

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}

/-- The actual inverse supplies a path back on both inputs, with no new
    keys. We do not suppose that every native wire is a hold. -/
theorem fromReverse (D : Distinction C hr b u v x y) (p q : LocalWord)
    (spend : charge p ⊆ keys)
    (rev : IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w k => k ∈ resource g w) step p q) :
    charge q = ∅ ∧ charge ((u.append p).append (offer q)) = keys ∧
    charge ((v.append p).append (offer q)) = keys ∧
    InClass C gTwo (launch b) ⟨gTwo,(u.append p).append (offer q)⟩ ∧
    ¬InClass C gTwo (launch b) ⟨gTwo,(v.append p).append (offer q)⟩ := by
  obtain ⟨_,freeQ,h,h',run,back,inv,_⟩ := rev
  have zero := emptyOf q freeQ
  have paid : keys ∪ charge (p.append (offer q)) = keys := by
    rw [charge_append,offer,charge_append,zero,Finset.empty_union]
    exact Finset.union_eq_left.mpr (Finset.union_subset spend (Cells151.cost _))
  have fee : calibration gTwo (keys ∪ charge (p.append (offer q))) ≤ cap C gTwo := by
    rw [paid]
    exact fit D.1
  have undo (z : Room) : Executes step q (h z) z := (back (h z) z).mpr (inv z).symm
  have sep := survives D p q ((run x _).mpr rfl) ((run y _).mpr rfl)
    (undo x) (undo y) rfl rfl fee
  rw [Word.append_assoc,Word.append_assoc]
  exact ⟨zero,by rw [charge_append,D.1.1.2.2.2.1,paid],
    by rw [charge_append,D.2.1.1.2.2.2.1,paid],sep⟩

theorem emptyMerge (D : Distinction C hr b u v x y) :
    joined C hr b (u.append foldWord) (v.append foldWord) (folded x) (folded y) :=
  equalAtZero (foldPaid D.1) (foldPaid D.2.1) D.2.2.1

theorem noInverse (D : Distinction C hr b u v x y) (q : LocalWord) :
    ¬IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
      (fun g w k => k ∈ resource g w) step foldWord q := by
  intro rev
  have sub : charge foldWord ⊆ keys := by rw [free]; exact Finset.empty_subset _
  obtain ⟨_,_,_,yes,no⟩ := fromReverse D foldWord q sub rev
  exact no (((emptyMerge D).2.2.2.2 ⟨gTwo,offer q⟩).mp yes)

/-- Independent of how one labels the K2 readouts or supplies the table. -/
theorem notHold (D : Distinction C hr b u v x y) {ι T : Type*}
    (reads : T → Room → Bool) (dist : ι → T) (G : ι → ι → ℝ)
    (sigma : Equiv.Perm ι) (flip : ι → Bool) :
    ¬IsHoldWord (Record := Rec) (Raw := St) (InClass C)
      (fun g w k => k ∈ resource g w) step foldWord reads dist G sigma flip := by
  rintro ⟨_,_,q,rev⟩
  exact noInverse D q rev

end Seeker.Raw280
