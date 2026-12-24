/-
name: APFSEO_That_a_drive_is_now_drawn_cannot_stay_true_through_a_common_turn_but_that_the_two_drives_agree_can_and_it_is_said_of_no_one_drive_alone
title: That a drive is now drawn cannot stay true through a common turn, but that the two drives agree can, and it is said of no one drive alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "What can stay true while the rings keep turning?" (Closet apf-seo/mobius-reentry-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. flip_drive, driver_reenters, drive_pin_stops, no_drive_hold: each drive goes over at every turn.
 2. orbit_criterion, relative_pin: what can be held through the turns.
 3. tie_fixed, runs_together, side_open, tie_joint, tie_wholly_joint: agreement is held, and jointly, in the sense of JointByTheTie.
 4. allowed_pin: what a pin allows.
note: The two are rings of one pair, and the rule that keeps the tie is supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheTwoDrivesOfAPairAndWhetherTheyAgree
import Theorems.Thm_APFSEO_What_the_original_pair_allows_tells_everything_the_rebuilt_pair_does_and_more_for_one_question_of_the_reference_rings_two_outputs_shows_the_common_turn
import Definitions.Def_APFSEO_TheQuestionOfTheReferenceRingsOwnTwoOutputs

set_option autoImplicit false

namespace ReentryStudy

open APFPaper1.Continuation APFMark.Inside LawsOfForm

open APFBuilder.OccupantRebuilt APFSib.HeldRingWorld

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1Finish

open APFPaper1.RecordOccupant APFB06.ByTheTie

open RingExperiment RawRotation WireCheck

open APFSib.Basement

theorem flip_drive (i : Fin 2) (o : PairState) : driveAt i (advance o) = !driveAt i o := by
  change decide (xor (o (i,true)) true = xor (o (i,false)) false) =
    !decide (o (i,false) = o (i,true))
  cases o (i,false) <;> cases o (i,true) <;> rfl

theorem driver_reenters (i : Fin 2) (o : PairState) :
    ReEnters (fun t => driveAt i (advance^[t] o)) := by
  intro n
  change driveAt i (advance^[n.succ] o) = value (Form.cross (normal (driveAt i (advance^[n] o))))
  rw [Function.iterate_succ_apply',flip_drive]
  cases driveAt i (advance^[n] o) <;> rfl

theorem allowed_pin (f : PairState → Bool) (b : Bool) (o : PairState) :
    o ∈ allowed (pin f) {b} ↔ f o = b := by
  change (∀ r ∈ ({b} : Finset Bool), f o = r) ↔ _
  simp

theorem orbit_criterion (f : PairState → Bool) (b : Bool) (o : PairState) (i : Fin 2) :
    HeldOnD driveAt (pin f) {b} advance i o ↔ ∀ n : ℕ, f (advance^[n] o) = b :=
  ⟨fun h n => (allowed_pin _ _ _).mp (h.1 n),
   fun h => ⟨fun n => (allowed_pin _ _ _).mpr (h n),driver_reenters i o⟩⟩

/-- A drive bit that must still be true of the current state forbids the
    very next turn. A stored report about a previous state is a different condition. -/
theorem drive_pin_stops (i : Fin 2) (o : PairState) :
    o ∈ allowed (pin (driveAt i)) {driveAt i o} ∧
    advance o ∉ allowed (pin (driveAt i)) {driveAt i o} := by
  rw [allowed_pin,allowed_pin,flip_drive]
  cases driveAt i o <;> simp

theorem no_drive_hold (i j : Fin 2) (b : Bool) (o : PairState) :
    ¬ HeldOnD driveAt (pin (driveAt i)) {b} advance j o := by
  intro h
  have e : driveAt i o = b := (orbit_criterion _ _ _ _).mp h 0
  subst b
  exact (drive_pin_stops i o).2 (h.1 1)

theorem relative_pin (p : Rd 1) (o : PairState) (i : Fin 2) :
    HeldOnD driveAt (pin (fun x => relative x p)) {relative o p} advance i o := by
  rw [orbit_criterion]
  exact fun n => congrFun (co_rotate o n) p

theorem tie_fixed (o : PairState) : tied (advance o) = tied o := by
  rw [tied,flip_drive,flip_drive]
  simp [tied]

theorem runs_together (i : Fin 2) (o : PairState) :
    HeldOnD driveAt (pin tied) {tied o} advance i o := by
  rw [orbit_criterion]
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',tie_fixed,ih]

theorem side_open (i : Fin 2) (o : PairState) :
    NoSide driveAt (pin tied) {tied o} i := by
  have a := (allowed_pin tied (tied o) o).mpr rfl
  have b := (allowed_pin tied (tied o) (advance o)).mpr (tie_fixed o)
  have e := flip_drive i o
  cases h : driveAt i o with
  | false => exact ⟨⟨advance o,b,by rw [e,h];rfl⟩,o,a,h⟩
  | true => exact ⟨⟨o,a,h⟩,advance o,b,by rw [e,h];rfl⟩

theorem tie_joint (o : PairState) :
    JointByTheTie driveAt (pin tied) {tied o} Finset.univ tied := by
  refine ⟨?_,?_,⟨tied o,⟨o,(allowed_pin _ _ _).mpr rfl⟩,?_⟩,fun i _ => side_open i o⟩
  · intro x y h
    unfold tied
    rw [h 0 (Finset.mem_univ _),h 1 (Finset.mem_univ _)]
  · exact ⟨place agree,place plusQ,by decide⟩
  · exact fun y hy => (allowed_pin _ _ _).mp hy

theorem tie_wholly_joint (o : PairState) :
    WhollyJointByTheTie driveAt (pin tied) {tied o} Finset.univ tied := by
  refine ⟨tie_joint o,?_⟩
  intro F h f
  obtain ⟨i,_,hi⟩ := Finset.exists_of_ssubset h
  let j := if i = 0 then (1 : Fin 2) else 0
  have hj (k : Fin 2) (hk : k ∈ F) : k = j := by
    have ne : k ≠ i := by intro e; exact hi (e ▸ hk)
    unfold j
    fin_cases i <;> fin_cases k <;> first | rfl | exact absurd rfl ne
  obtain ⟨⟨x,hx,a⟩,y,hy,b⟩ := side_open j o
  cases t : f j with
  | true =>
    refine ⟨x,hx,?_⟩
    intro k hk
    rw [hj k hk,t,a]
  | false =>
    refine ⟨y,hy,?_⟩
    intro k hk
    rw [hj k hk,t,b]

end ReentryStudy
