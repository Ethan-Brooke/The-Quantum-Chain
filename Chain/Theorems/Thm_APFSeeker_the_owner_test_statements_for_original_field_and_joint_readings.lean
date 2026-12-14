/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_owner_test_statements_for_original_field_and_joint_readings
title: Owner test in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, OwnerTest141.lean and its original source and build records.
statement: In the original unswept service histories, a further first-way lap and the original home writer already suffice on the one-i sector, using old keys.
-/
import Definitions.Def_APFSeeker_TheOwnerTestForOriginalFieldAndJointReadings

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open APFPaper6.TwoWaysGrid (openAt JField zeroJ)

open APFOccupant.TwoOccupants (Joint knockA knockB knocks_square_to_minus_and_commute)

open Seeker.Dispatch (Room keys)

open Seeker.Match128 (finished)

open Seeker.Pair083 (named83)

open Seeker.Probe131 (returned returnWord)

open Seeker.Return (satisfies)

namespace Seeker.OwnerTest141

theorem runIff (s t : Room) :
    Executes step probe s t ↔ openAt true dest true s.1.2 ∧ t = finish s := by
  constructor
  · rintro ⟨u,⟨h,rfl⟩,v,⟨_,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    have written : (finish s).1.1 entry = true := by
      change Function.update s.1.1 entry true entry = true
      exact Function.update_self ..
    exact ⟨_,⟨h,rfl⟩,_,⟨written,rfl⟩,rfl⟩

private theorem witness (b : Bool) : TwoWays.firstOpen true ((TwoWaysGrid.tickFirst 0 (TwoWaysGrid.tickFirst 2
    (TwoWaysGrid.tickFirst 1 (TwoWaysGrid.tickFirst 0 (TwoWaysGrid.tickFirst 2
    (TwoWaysGrid.tickFirst 1 (finished b named83).1.2)))))) dest site) := by
  rw [Match128.finishedField128]
  cases b <;> change _ ≠ _ <;> decide +kernel

theorem ready (b : Bool) : openAt true dest true (returned b true true).1.2 := by
  have stepA (r : Room) : (FieldLap130.afterLap true r).1.2 =
      TwoWaysGrid.tickFirst 0 (TwoWaysGrid.tickFirst 2 (TwoWaysGrid.tickFirst 1 r.1.2)) := rfl
  simp only [returned,Probe131.after,stepA,openAt,TwoWaysGrid.openFirstAt]
  exact ⟨site,witness b⟩

theorem closed (b : Bool) : ¬ openAt true dest true (returned b false false).1.2 := by
  rintro ⟨q,found⟩
  have ran := (executes_append step (FieldLap130.lap false) (FieldLap130.lap false)
    (finished b named83) (returned b false false)).2
    ⟨_,FieldLap130.run false _,FieldLap130.run false _⟩
  have bound := Travel131.propagated true _ ran 0 (Travel131.atSource b true named83)
  have e := bound dest q (by change (0 : ℤ) < 6; decide)
  change TwoWays.firstOpen true ((returned b false false).1.2 dest q) at found
  rw [e] at found
  exact found rfl

theorem readIff (b arm : Bool) :
    (∃ t, Executes step probe (returned b arm arm) t) ↔ arm = true := by
  cases arm
  · apply iff_of_false _ (by decide)
    rintro ⟨t,h⟩
    exact closed b ((runIff _ t).1 h).1
  · exact iff_of_true ⟨_,(runIff _ _).2 ⟨ready b,rfl⟩⟩ rfl

/-- Even a yes/no prediction of this one actual experiment cannot factor through
    the unaugmented two-occupant integer joint after its two local knock squares. -/
theorem noJointAnswer (b : Bool) (x : Joint) :
    ¬ ∃ prediction : Joint → Prop,
      (prediction (knockA (knockA x)) ↔ ∃ z, Executes step probe (returned b true true) z) ∧
      (prediction (knockB (knockB x)) ↔ ∃ z, Executes step probe (returned b false false) z) := by
  rintro ⟨prediction,a,c⟩
  obtain ⟨aa,bb,_⟩ := knocks_square_to_minus_and_commute x
  have left := a.mpr ((readIff b true).mpr rfl)
  rw [aa,← bb] at left
  exact Bool.noConfusion ((readIff b false).mp (c.mp left))

/-- In the original unswept service histories, a further first-way lap and the
    original home writer already suffice on the one-i sector, using old keys. -/
theorem noOneIPaidHome (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (roomForFour : 4 ≤ cap C gTwo) (b : Bool) (z : GaussianInt) :
    ¬ ∃ predicts : Joint → Prop, ∀ arm : Bool,
        (predicts ((if arm then knockA else knockB) (APFOccupant.TwoOccupants.oneI z)) ↔
          InClass C gTwo (FirstPairRecord.start site b named83) ⟨gTwo,Probe131.homeTest arm true⟩) := by
  rintro ⟨predicts,h⟩
  have yes := (h true).mpr ((HomeProbe131.admitted C hc hr b true true).mpr ⟨rfl,roomForFour⟩)
  change predicts (knockA _) at yes
  rw [APFOccupant.TwoOccupants.oneI_agrees] at yes
  exact Bool.noConfusion (((HomeProbe131.admitted C hc hr b false true).mp ((h false).mp yes)).1)

end Seeker.OwnerTest141
