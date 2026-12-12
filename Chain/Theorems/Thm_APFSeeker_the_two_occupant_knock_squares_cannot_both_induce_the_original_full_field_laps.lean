/-
APF research tree candidate, 2026-12-11
name: APFSeeker_the_two_occupant_knock_squares_cannot_both_induce_the_original_full_field_laps
title: Repeated local laps on the served field separate where the two integer knock squares agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib's two one-ring occupants over the integers, the signed original served field, the original native settling sweep and the two repeated-lap histories. Paper 1 Supplement v9.28, Paper 5 Supplement v7.33 and quantum_frontend_closure.py.
statement: At the corner (2,2,2) of the first coordinate, its two laps give a nonzero entry while two laps on the other coordinate leave zero. Both squares of the algebraic knocks are the same integer joint. No field encoding can intertwine both knocks along these two length-two orbits at the named cut.
-/
import Theorems.Thm_APFOccupant_two_occupants_at_a_joint_built_over_whole_numbers_carry_two_knocks_where_the_knock_is_the_same_knock_at_the_joint_one_gaussian_number_remains
import Theorems.Thm_APFSeeker_both_held_readings_are_reached_on_the_original_trial_and_do_not_determine_its_joint
import Theorems.Thm_APFSeeker_the_home_writer_calibrates_each_addressed_probe_lap_on_the_existing_four_keys
import Theorems.Thm_APFSeeker_each_reached_way_requires_its_own_ticks_on_the_original_shared_field

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField tickFirst tickSecond zeroJ)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge)
open APFOccupant.TwoOccupants (Joint knockA knockB knocks_square_to_minus_and_commute oneI oneI_agrees)
open Seeker.Match128 (finished)
open Seeker.Pair083 (named83)
open Seeker.Contact (Memory)
open Seeker.Probe131 (returned returnWord)
open Seeker.Return (settled satisfies)

namespace Seeker.KnockSquares131

local notation "first[" F "]" => tickFirst 0 (tickFirst 2 (tickFirst 1 F))
local notation "second[" F "]" => tickSecond 0 (tickSecond 2 (tickSecond 1 F))

private theorem fieldA (r : Dispatch.Room) : (FieldLap130.afterLap true r).1.2 = first[r.1.2] := rfl
private theorem fieldB (r : Dispatch.Room) : (FieldLap130.afterLap false r).1.2 = second[r.1.2] := rfl

theorem offHome (b : Bool) (m : Memory) :
    let F := (finished b m).1.2
    first[first[F]] ⟨2,2,2⟩ site ≠ zeroJ ∧ second[second[F]] ⟨2,2,2⟩ site = zeroJ := by
  dsimp only
  rw [Match128.finishedField128]
  cases b <;> constructor <;> decide +kernel

/-- Only the initial identification and the two specified arrows on each arm are required. -/
theorem noTwoStepEncoding (b : Bool) (m : Memory) {F : JField} (hF : F = (finished b m).1.2) :
    ¬ ∃ (x : Joint) (image : Joint → JField),
      image x = F ∧ image (knockA x) = first[image x] ∧ image (knockB x) = second[image x] ∧
      image (knockA (knockA x)) = first[image (knockA x)] ∧
      image (knockB (knockB x)) = second[image (knockB x)] := by
  rintro ⟨x,image,start,a,b',aa,bb⟩
  obtain ⟨left,right,_⟩ := knocks_square_to_minus_and_commute x
  have same := congrArg image (left.trans right.symm)
  rw [aa,bb,a,b',start,hF] at same
  have cell := congrArg (fun H : JField => H ⟨2,2,2⟩ site) same
  exact (offHome b m).1 (cell.trans (offHome b m).2)

theorem heldCut (b : Bool) (m : Memory) :
    let s := settled (finished b m)
    (∀ i, APFPaper5.K1.SideAndRing.held (Domain089.context89 s.2 i)) ∧
    ¬ ∃ (x : Joint) (image : Joint → JField), image x = s.1.2 ∧
      image (knockA x) = first[image x] ∧ image (knockB x) = second[image x] ∧
      image (knockA (knockA x)) = first[image (knockA x)] ∧
      image (knockB (knockB x)) = second[image (knockB x)] := by
  intro s
  have grid := (HeldReadings131.heldOnField b m).1
  exact ⟨(HeldReadings131.heldOnField b m).2.1, noTwoStepEncoding b m (congrArg Prod.snd grid)⟩

/-- At the source's one-i records the two integer knocks already agree after their first move. -/
theorem noOneIEncoding (b : Bool) (m : Memory) (z : GaussianInt) {F : JField}
    (hF : F = (finished b m).1.2) :
    ¬ ∃ image : Joint → JField, image (oneI z) = F ∧
      image (knockA (oneI z)) = first[image (oneI z)] ∧
      image (knockB (oneI z)) = second[image (oneI z)] := by
  rintro ⟨image,start,a,c⟩
  have same := congrArg image (oneI_agrees z)
  rw [a,c,start,hF] at same
  have cell := congrArg (fun H : JField => H Probe131.corner site) same
  have zero : second[(finished b m).1.2] Probe131.corner site = zeroJ := by
    rw [Match128.finishedField128]
    cases b <;> decide +kernel
  exact Travel131.atCorner b true m (cell.trans zero)

/-- The comparison uses the reached fields, before the next writer acts. Each repeated move has an admitted whole history. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b side : Bool) :
    let x := FirstPairRecord.start site b named83
    let w := returnWord side side
    let s := returned b side side
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (Match128.prepared b named83) (finished b named83) ∧
    InClass C gTwo (Match128.prepared b named83) Derivation.sameWord.val ∧
    Executes step w x s ∧ satisfies C hr s ∧
    ((returned b true true).1.2 ⟨2,2,2⟩ site ≠ zeroJ ∧ (returned b false false).1.2 ⟨2,2,2⟩ site = zeroJ) ∧
    charge w = insert Match128.key Dispatch.keys ∧ (∀ ε, Price086.bill86 ε w = 4*ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ t, Executes step u s t) ∧ calibration gTwo (insert Match128.key Dispatch.keys ∪ charge u) ≤ cap C gTwo) := by
  intro x w s
  obtain ⟨owner,member,service,ad,ran,good,_⟩ := HomeProbe131.namedReturn C hc hr b side
  have costW : charge w = insert Match128.key Dispatch.keys := by
    change charge ((Match128.word.append (FieldLap130.lap side)).append (FieldLap130.lap side)) = _
    rw [OccupiedFlight.charge_append,FieldLap130.cost,Finset.union_empty,OccupiedFlight.charge_append,
      FieldLap130.cost,Finset.union_empty,Run128.chargeAll]
  have size : calibration gTwo (charge w) = 4 := by rw [costW,← Run128.chargeAll]; exact Run128.sizeAll
  have compare : (returned b true true).1.2 ⟨2,2,2⟩ site ≠ zeroJ ∧
      (returned b false false).1.2 ⟨2,2,2⟩ site = zeroJ := by
    simp only [returned,Probe131.after,fieldA,fieldB]
    exact offHome b named83
  exact ⟨owner,member,service,ad,ran,good,compare,costW,
    fun ε => by change ε * calibration gTwo (charge w) = _; rw [size,mul_comm],
    by change ((∃ t, Executes step w x t) ∧ calibration gTwo (charge w) ≤ _) ↔ _; rw [size]; exact and_iff_right ⟨_,ran⟩,
    fun {j} u => by rw [← costW]; exact Close124.fitsAfter C w ran u⟩

end Seeker.KnockSquares131
