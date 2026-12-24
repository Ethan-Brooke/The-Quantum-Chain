/-
name: APFSEO_Of_one_ring_alone_no_question_but_a_constant_is_kept_through_its_own_turns_and_of_the_two_drives_alone_every_kept_question_is_whether_they_agree
title: Of one ring alone no question but a constant is kept through its own turns, and of the two drives alone every kept question is whether they agree
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. one_ring_joint, single_ring_only_constant: a relation of one ring's two outputs holds at an instant and is not kept.
 2. two_drive_classification: the kept questions of two drives.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_AQuestionOfOneRingsOutputsAndAQuestionOfTwoDrives
import Theorems.Thm_APFSEO_A_question_answered_yes_leaves_a_mark_that_stays_while_the_rings_turn_on_though_the_thing_it_said_may_no_longer_be_true
import Definitions.Def_APFSEO_TheQuestionWhetherTheTwoDrivesDiffer

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

open APFSib.Basement

theorem one_ring_joint (o : PairState) :
    JointByTheTie referenceGate (pin (driveAt 0)) {driveAt 0 o} Finset.univ (driveAt 0) := by
  refine ⟨?_,?_,⟨driveAt 0 o,⟨o,(allowed_pin _ _ _).mpr rfl⟩,?_⟩,?_⟩
  · intro x y h
    have a : x (0,false) = y (0,false) := h false (Finset.mem_univ _)
    have b : x (0,true) = y (0,true) := h true (Finset.mem_univ _)
    unfold driveAt
    rw [a,b]
  · exact ⟨place agree,advance (place agree),by decide⟩
  · exact fun y hy => (allowed_pin _ _ _).mp hy
  · intro i _
    have a := (allowed_pin (driveAt 0) (driveAt 0 o) o).mpr (rfl : driveAt 0 o = driveAt 0 o)
    have b : advance (advance o) ∈ APFPaper1.RecordOccupant.allowed (pin (driveAt 0)) {driveAt 0 o} := by
      rw [allowed_pin,flip_drive,flip_drive,Bool.not_not]
    have s : referenceGate i (advance (advance o)) = !referenceGate i o := by
      exact two_common_knocks_turn_every_output_over o (0,i)
    cases h : referenceGate i o with
    | false => exact ⟨⟨_,b,by rw [s,h];rfl⟩,o,a,h⟩
    | true => exact ⟨⟨o,a,h⟩,_,b,by rw [s,h];rfl⟩

/-- A single fixed constraint on the two reference gates that is compatible
    with even one entire orbit must be constant on the four gate pairs. -/
theorem single_ring_only_constant (F : Bool → Bool → Bool) (o : PairState) (b : Bool)
    (h : HeldOn (pin (fun x => F (x (0,false)) (x (0,true)))) {b} advance o) :
    ∀ a c, F a c = b := by
  obtain ⟨n,f,g⟩ := some_common_knocks_bring_a_ring_to_its_first_state o
  have r (k : ℕ) := (allowed_pin (fun x => F (x (0,false)) (x (0,true))) b _).mp (h k)
  let x := advance^[n] o
  have u : x (0,false) = false := f
  have v : x (0,true) = false := g
  have one (k : ℕ) :
      F ((advance^[k] x) (0,false)) ((advance^[k] x) (0,true)) = b := by
    unfold x
    rw [← Function.iterate_add_apply]
    rw [Nat.add_comm]
    exact r _
  have a := one 0
  have d := one 1
  have e := one 2
  have j := one 3
  have k : F (x (0,false)) (x (0,true)) = b := a
  change F (xor (x (0,true)) true) (xor (x (0,false)) false) = b at d
  have both (p : Fin 2 × Bool) : (advance^[2] x) p = !(x p) :=
    two_common_knocks_turn_every_output_over x p
  rw [both,both,u,v] at e
  rw [u,v] at k d
  change F (xor ((advance^[2] x) (0,true)) true)
    (xor ((advance^[2] x) (0,false)) false) = b at j
  rw [both,both,u,v] at j
  intro q t
  cases q <;> cases t
  · exact k
  · exact j
  · exact d
  · exact e

/-- At drive resolution the relation is exhaustive. Among questions about
    both drive bits alone, every stable question is a function of agreement. -/
theorem two_drive_classification (F : Bool → Bool → Bool) :
    (∀ o, HeldOnD driveAt (pin (ofDrives F)) {ofDrives F o} advance 0 o) ↔
    ∃ f : Bool → Bool, ∀ o, ofDrives F o = f (tied o) := by
  constructor
  · intro h
    refine ⟨F true,?_⟩
    intro o
    have a : ofDrives F (advance o) = ofDrives F o := (orbit_criterion _ _ _ _).mp (h o) 1
    unfold ofDrives at a
    rw [flip_drive,flip_drive] at a
    unfold ofDrives tied
    cases u : driveAt 0 o <;> cases v : driveAt 1 o
    · rw [u,v] at a
      exact a.symm
    · rw [u,v] at a
      exact a.symm
    · rfl
    · rfl
  · rintro ⟨f,h⟩ o
    rw [orbit_criterion]
    intro n
    rw [h,h o, (orbit_criterion _ _ _ _).mp (runs_together 0 o) n]

end ReentryStudy
