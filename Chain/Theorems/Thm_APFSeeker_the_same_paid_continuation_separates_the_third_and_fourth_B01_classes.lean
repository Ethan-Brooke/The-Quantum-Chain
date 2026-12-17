/-
APF Foundation Ledger — private research, Seeker 186
name: APFSeeker_the_same_paid_continuation_separates_the_third_and_fourth_B01_classes
title: The same original word separates the B01 classes of successive cuts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement section on continuation identity, the original profileReading and the paid tests of pass 185.
statement: Both polarities are original words with no new address. The third and fourth objects differ even with the entire spent prefix charged.
-/
import Theorems.Thm_APFSeeker_matching_the_paid_third_update_sign_is_equivalent_to_E4_with_four_equal_arrivals
import Definitions.Def_APFOccupant_TheOriginalObjectOfARawPossibilityItsB01ClassAndTheReadingOfEachOriginalWordOffItsProfile

set_option autoImplicit false

namespace Seeker.Profile186
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)


/-- Membership at a raw representative is exactly the installed Boolean profile reading. -/
theorem reads (C : NNReal) (x : Room) (u : WordFrom Fr gTwo) :
    profileReading step resource calibration (cap C) gTwo u (cls C x) = true ↔
      InClass C gTwo x u := by
  classical
  change @decide (InClass C gTwo x u) (Classical.propDecidable _) = true ↔ _
  exact decide_eq_true_iff

/-- A test inside the original keys cannot change the capacity decision.
    In particular it is an honest question at the cut as well as after its paid prefix. -/
theorem paidRead (C : NNReal) (hr : Respects C) (b : Bool) (w : LocalWord)
    (x : Room) (ok : Complete C hr b w x) (a : LocalWord) (small : charge a ⊆ keys)
    (answer : Prop) (test : ∀ y, Executes step a x y ↔ answer ∧ y = x) :
    charge (w.append a) = keys ∧
    (profileReading step resource calibration (cap C) gTwo ⟨gTwo,a⟩ (cls C x) = true ↔ answer) ∧
    (profileReading step resource calibration (cap C) gTwo ⟨gTwo,w.append a⟩
        (cls C (launch b)) = true ↔ answer) := by
  obtain ⟨_,ad,_,cost,_,suffix⟩ := ok
  have fit := ad.2
  change calibration gTwo (charge w) ≤ cap C gTwo at fit
  rw [cost] at fit
  have cheap : calibration gTwo (charge a) ≤ cap C gTwo :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card small)) fit
  have iffRun : (∃ y, Executes step a x y) ↔ answer := by
    refine ⟨?_,fun pass => ⟨x,(test x).mpr ⟨pass,rfl⟩⟩⟩
    rintro ⟨y,go⟩
    exact ((test y).mp go).1
  rw [charge_append,cost,Finset.union_eq_left.mpr small,reads,reads,suffix,
    Finset.union_eq_left.mpr small]
  exact ⟨rfl,⟨fun h => iffRun.mp h.1,fun h => ⟨iffRun.mpr h,cheap⟩⟩,
    ⟨fun h => iffRun.mp h.1,fun h => ⟨iffRun.mpr h,fit⟩⟩⟩

/-- The original class, rather than raw syntax or a gate label, must change. -/
theorem apart (C : NNReal) (hr : Respects C) (b : Bool) (k : Fin 2)
    (s : Room) (p : Phase) (test : Tested k s p)
    (w u : LocalWord) (x : Complete C hr b w (cut k s 3))
    (y : Complete C hr b u (cut k s 4)) :
    cls C (cut k s 3) ≠ cls C (cut k s 4) := by
  have left := (paidRead C hr b w _ x (ask k p (input p)) (Tap150.calibratedCost _ _ _)
    _ (test.2.2.2.2.2.1 (input p))).2.1.mpr rfl
  have right := (paidRead C hr b u _ y (ask k p (input p)) (Tap150.calibratedCost _ _ _)
    _ (test.2.2.2.2.2.2.1 (input p))).2.1
  intro e
  rw [e] at left
  have bad := right.mp left
  cases h : input p <;> simp [h] at bad

end Seeker.Profile186
