/-
name: APFSeeker_On_the_rebuilt_occupant_no_fixed_run_of_holds_and_draws_that_runs_for_two_states_can_bring_different_relative_readings_to_the_same
title: On the rebuilt occupant no fixed run of holds and draws that runs for two states can bring different relative readings to the same
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 fixed, stillApart, atPair: so the loss of the original wires is not one of its holds.
note: P11 is not claimed derived and stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_For_the_two_families_of_the_example_one_question_of_two_contacts_of_a_single_member_runs_for_the_one_family_and_not_for_the_other_whichever_way_the_members_are_ordered
import Theorems.Thm_APFSeeker_What_can_follow_a_state_of_the_rebuilt_occupant_is_fixed_by_the_relative_phases_of_its_rings_and_the_set_of_records_kept_and_fixes_both
import Definitions.Def_APFSeeker_OneColumnOfTheExampleAndAQuestionOfOneOfItsMembers

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw376

open Seeker.Raw375

open Seeker.Raw374

open APFB01 (physicalClass PhysicalState)

open Astra.OriginalMergeScope (blocks)

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

variable {m : Made}

/-- A single fixed continuation of the rebuilt room preserves and reflects
    sameness of the relative readings, including between different books. -/
theorem fixed {a b : ℕ} (w : Word Fr a b) {x y : StM m a} {s t : StM m b}
    (p : Executes (stepM m) w x s) (q : Executes (stepM m) w y t) :
    visible m s = visible m t ↔ visible m x = visible m y := by
  induction w with
  | nil =>
    change x = s at p
    change y = t at q
    rw [p,q]
  | cons f w ih =>
    obtain ⟨u,h,r⟩ := p
    obtain ⟨v,k,z⟩ := q
    rw [ih r z]
    cases f with
    | draw i =>
      obtain ⟨rfl,_⟩ := h
      obtain ⟨rfl,_⟩ := k
      rfl
    | hold H =>
      obtain ⟨rfl,_⟩ := h
      obtain ⟨rfl,_⟩ := k
      simp only [visible,m.acts]
      exact which_ring_is_read_against_is_a_name H _ _

include hC in
theorem stillApart {a b : ℕ} (w : Word Fr a b) {x y : StM m a} {s t : StM m b}
    (p : Executes (stepM m) w x s) (q : Executes (stepM m) w y t)
    (e : visible m x ≠ visible m y) : CtM m δ C b s ≠ CtM m δ C b t := by
  intro eq
  exact e ((fixed w p q).mp (funext fun i => each_reading_is_fixed m δ C hC b i s t eq))

include hC in
theorem atPair {a b : Bool} {k : ℕ} (w : Word Fr 8 k)
    {s t : StM ofMarks k}
    (p : Executes (stepM ofMarks) ((merged (loadPair false a)).append w) (seatM ofMarks _) s)
    (q : Executes (stepM ofMarks) ((merged (loadPair true b)).append w) (seatM ofMarks _) t) :
    CtM ofMarks δ C k s ≠ CtM ofMarks δ C k t := by
  obtain ⟨x,hx,rx,_⟩ := completed ofMarks (loadPair false a)
  obtain ⟨y,hy,ry,_⟩ := completed ofMarks (loadPair true b)
  obtain ⟨u,h,r⟩ := (executes_append _ _ _ _ _).mp p
  obtain ⟨v,g,l⟩ := (executes_append _ _ _ _ _).mp q
  rw [uniqueEnd _ h hx] at r
  rw [uniqueEnd _ g hy] at l
  apply stillApart δ C hC w r l
  unfold visible
  intro e
  have eq : (finish (loadPair false a) : Outs 8) = finish (loadPair true b) :=
    Eq.trans (α := Outs 8) rx.symm (Eq.trans (α := Outs 8) e ry)
  have f := congrFun eq ((0:Fin 8),false)
  have d := congrFun eq ((0:Fin 8),true)
  cases a <;> cases b <;> contradiction

end Seeker.Raw376
