/-
APF Foundation Ledger — private research, Seeker 304
name: APFSeeker_on_the_original_fixed_field_no_lost_alternative_is_equivalent_to_one_physical_return_for_the_whole_family
title: A common return exists exactly when the alternatives stay distinct
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B01 and B06, R115 and master 215307ec.
statement: Any family of originally distinct profiles on this fixed field and book, with both listed places lit and complete histories. One native wire works for all alternatives and every paid continuation. No inverse of the given word is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_permutation_of_interior_values_has_an_unconditional_word_and_a_return_for_every_paid_future
import Theorems.Thm_APFSeeker_on_the_lit_receiver_the_eighteen_cell_tests_determine_the_complete_paid_future_at_fixed_grid_and_book

set_option autoImplicit false

namespace Seeker.Return304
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

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

open Seeker.Recovery302
open APFSib.Basement (HeldOnD ReEnters)
open APFMark.Inside (runWire)

open Seeker.Reentry303

variable {C : NNReal} {n : Fin 4}

variable {I : Type} {hr : Respects C} {b : Bool} {p q : I → LocalWord} {x y : I → Room}

/-- One permutation, chosen before the branch. Its implementation has
a second native wire giving the inverse on all readings, even off the family. -/
theorem liftFamily (d : ∀ i, Complete C hr b (p i) (x i))
    (e : ∀ i, Complete C hr b (q i) (y i))
    (litX : ∀ i, litAt (x i)) (litY : ∀ i, litAt (y i))
    (frame : ∀ i, (y i).1 = (x i).1)
    (first : Function.Injective (fun i => bits (x i)))
    (last : Function.Injective (fun i => bits (y i))) :
    ∃ u v : Wire twoModulators.dims,
      charge (instruction u) = ∅ ∧ charge (instruction v) = ∅ ∧
      (∀ s, InClass C gTwo s ⟨gTwo,instruction u⟩ ∧
        InClass C gTwo s ⟨gTwo,instruction v⟩ ∧
        agrees (push v (push u s)) s ∧ agrees (push u (push v s)) s) ∧
      (∀ w : LocalWord, ¬ IsAdmittedReverse (Record := Rec) (Raw := St) (InClass C)
        (fun g a j => j ∈ resource g a) step (instruction u) w) ∧
      ∀ i, Executes step (instruction u) (y i) (push u (y i)) ∧
        restored C hr b (p i) ((q i).append (instruction u)) (x i) (push u (y i)) := by
  let _ : Finite I := Finite.of_injective _ first
  obtain ⟨f,law⟩ := Equiv.Perm.exists_extending_pair (fun i => bits (y i))
    (fun i => bits (x i)) last first
  obtain ⟨u,v,fee,back,tab,same,undo,raw⟩ := permutation C f
  refine ⟨u,v,fee,back,undo,raw,?_⟩
  intro i
  have endAt := paidWire (e i) (litY i) fee (same (y i))
  refine ⟨runOne u _,restoreAt (d i) endAt ?_⟩
  apply litAgree ((same (y i)).1.trans (frame i)) _ (litX i) ((tab _ (litY i)).trans (law i))
  unfold litAt
  rw [(same (y i)).2]
  exact litY i

/-- Even an arbitrary common executable word, with no price limit, cannot
undo the loss of an earlier physical distinction once all cells agree. -/
theorem necessary (sep : Function.Injective (fun i => InClass C gTwo (x i)))
    (fixed : ∀ i j, (y i).1 = (y j).1) (lit : ∀ i, litAt (y i))
    (w : LocalWord) (z : I → Room)
    (runs : ∀ i, Executes step w (y i) (z i))
    (undo : ∀ i, InClass C gTwo (z i) = InClass C gTwo (x i)) :
    Function.Injective (fun i => bits (y i)) := by
  intro i j eq
  have a := litAgree (fixed i j) (lit i) (lit j) eq
  have ends := ((Return297.stable a w).2 _ _ (runs i) (runs j)).2.1 C
  exact sep ((undo i).symm.trans (ends.trans (undo j)))

theorem profileIff (d : ∀ i, Complete C hr b (p i) (x i))
    (fixed : ∀ i j, (x i).1 = (x j).1) (lit : ∀ i, litAt (x i)) :
    Function.Injective (fun i => InClass C gTwo (x i)) ↔
      Function.Injective (fun i => bits (x i)) := by
  exact ⟨fun h i j a => h ((observableBits (d i) (d j) (fixed i j)
      (lit i) (lit j)).1.mpr a),
    fun h i j a => h ((observableBits (d i) (d j) (fixed i j)
      (lit i) (lit j)).1.mp a)⟩

theorem familyIff (d : ∀ i, Complete C hr b (p i) (x i))
    (e : ∀ i, Complete C hr b (q i) (y i))
    (fixed : ∀ i j, (x i).1 = (x j).1)
    (litX : ∀ i, litAt (x i)) (litY : ∀ i, litAt (y i))
    (frame : ∀ i, (y i).1 = (x i).1)
    (sep : Function.Injective (fun i => InClass C gTwo (x i))) :
    Function.Injective (fun i => InClass C gTwo (y i)) ↔
      commonReturn C hr b p q x y := by
  have eq (i j : I) := (frame i).trans ((fixed i j).trans (frame j).symm)
  rw [profileIff e eq litY]
  constructor
  · intro good
    obtain ⟨u,_,fee,_,_,_,done⟩ := liftFamily d e litX litY frame
      ((profileIff d fixed litX).mp sep) good
    exact ⟨u,fee,done⟩
  · rintro ⟨u,_,back⟩
    exact necessary sep eq litY (instruction u) (fun i => push u (y i))
      (fun i => (back i).1) (fun i => (back i).2.2.2.1)

end Seeker.Return304
