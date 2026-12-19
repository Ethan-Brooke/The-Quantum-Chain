/-
APF Foundation Ledger — private research, Seeker 287
name: APFSeeker_the_source_form_does_not_fix_the_partner_and_one_shared_start_reaches_every_phase_pair
title: The full first ring stays literally unchanged under the second knock and all sixteen controls are served
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 285 and 286 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: The full first ring stays literally unchanged under the second knock and all sixteen controls are served. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_second_sign_reports_motion_at_every_phase_without_a_known_partner_start
import Theorems.Thm_APFSeeker_one_snapshot_of_an_unfinished_knock_requires_five_cells_and_the_five_are_unique

set_option autoImplicit false

namespace Seeker.Raw287

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284 Seeker.Raw286

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r : Stage} {p q : Fin 4}

open APFMark.Inside (firstOf)

theorem freePartner (h : served C hr b w s (p,q)) :
    served C hr b (w.append (nativeWord 1)) (after 1 s) (p,q+1) ∧
    (after 1 s).1 = s.1 ∧ firstOf (after 1 s).2 = firstOf s.2 ∧
    (after 1 s).2.1 = s.2.1 ∧ residual C (after 1 s) ≠ residual C s := by
  have d := secondPaid h
  refine ⟨d,rfl,?_,?_,?_⟩
  · exact (APFMark.Wired.a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part s.2).2
  · funext i
    fin_cases i <;> rfl
  · intro eq
    have n : q+1 = q := congrArg Prod.snd (Frame194.recover d h eq)
    exact (by fin_cases q <;> decide : q+1 ≠ q) n

theorem firstOptions (h : served C hr b w s (1,q)) (i : Fin 4) :
    ∃ u : LocalWord, ∃ z : Room, served C hr b (w.append u) z (i,q) ∧ z.1 = s.1 := by
  have a := firstPaid h
  have d := firstPaid a
  have e := firstPaid d
  fin_cases i
  · refine ⟨((nativeWord 0).append (nativeWord 0)).append (nativeWord 0),
      after 0 (after 0 (after 0 s)),?_,rfl⟩
    rw [← Word.append_assoc,← Word.append_assoc]
    exact e
  · exact ⟨.nil _,s,by rw [Word.append_nil]; exact h,rfl⟩
  · exact ⟨nativeWord 0,after 0 s,a,rfl⟩
  · exact ⟨(nativeWord 0).append (nativeWord 0),after 0 (after 0 s),
      by rw [← Word.append_assoc]; exact d,rfl⟩

theorem allStarts (h : served C hr b w s (1,1)) (i j : Fin 4) :
    ∃ u : LocalWord, ∃ z : Room, served C hr b (w.append u) z (i,j) ∧ z.1 = s.1 := by
  obtain ⟨v,y,d,g⟩ := partners h j
  obtain ⟨u,z,a,e⟩ := firstOptions d i
  exact ⟨v.append u,z,by rw [← Word.append_assoc]; exact a,e.trans g⟩

theorem exactFive :
    ∃ u : Fin 9 → Bool, separates u ∧
      Finset.univ.filter (fun i => u i = true) = ({0,2,6,7,8} : Finset (Fin 9)) := by
  let u : Fin 9 → Bool := fun i => decide (i ∈ ({0,2,6,7,8} : Finset (Fin 9)))
  refine ⟨u,?_,?_⟩
  · exact sufficient u (by decide) (by decide) (by decide) (by decide) (by decide)
  · ext i
    simp [u]

end Seeker.Raw287
