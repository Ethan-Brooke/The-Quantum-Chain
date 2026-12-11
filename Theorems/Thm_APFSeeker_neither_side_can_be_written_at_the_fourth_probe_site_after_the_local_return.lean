/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_neither_side_can_be_written_at_the_fourth_probe_site_after_the_local_return
title: The two native side writes at the probe site after return
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 37 Supplement v0.17, original radius theorem and the two Seeker 117 histories.
status: Original second-way fragments at the aligned clock, at the specified site and cut.
statement: Both side-making fragments fail on the recovered history at the onward frontier. In the named trial the separate opposite-side entry stays blank even when the positive probe succeeds.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_named_original_preparations_leave_the_probe_entry_blank_before_making

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFOne.TurnWriter
open Seeker.Reuse116 (finish depth routeFacts)
open Seeker.Dispatch (Room)
open Seeker.Derivation (flatFinish sameWord)
open Seeker.Radius102 (elapsed height102 test)
open Seeker.Coupling (height)
open Seeker.Return (satisfies)
namespace Seeker.Probe119

/-- Neither book address admits its native side read before the named probe. -/
theorem noReadBefore (m : Seeker.Contact.Memory) (b : Bool) (r : Seeker.Reuse116.Route)
    (q : V3) (s : Bool) :
    ¬ ∃ z, Executes step (Word.single (Fr.grid _ (.rd (0,0) false q s)))
      (finish b r (flatFinish m)) z := by
  rintro ⟨_,_,⟨ok,_⟩,_⟩
  change (finish b r (flatFinish m)).1.1 (TiedGrid.wayRec false (0,0) q s) = true at ok
  rw [Fresh119.namedSidesBlank] at ok
  contradiction

/-- At the measurement place even a making of the other side has no field support on return. -/
theorem noMakeOnRecover (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) (q : V3)
    (hq : height q = elapsed (depth b .onward) .first) (s : Bool) :
    ¬ ∃ z, Executes step (Word.single (Fr.grid _ (.mk (0,0) false q s)))
      (finish b .recover y) z := by
  let w : Word Fr gTwo gTwo := Word.single (.grid _ (.mk (0,0) false q s))
  intro go
  have one : calibration gTwo (resource gTwo ⟨gTwo,w⟩) = 1 := by
    change (({_} : Finset (Rec gTwo)).card : NNReal) = 1
    simp
  have yes : InClass C gTwo (finish b .recover y) ⟨gTwo,w⟩ :=
    ⟨go, one.trans_le (hc.trans (le_add_of_nonneg_right zero_le))⟩
  rw [(routeFacts C hc hr run b .recover).2.2.2.2.2] at yes
  obtain ⟨⟨_,_,⟨ok,_⟩,_⟩,_⟩ := yes
  change TwoWaysGrid.openSecondAt q s _ at ok
  obtain ⟨p,hp⟩ := ok
  have hy : y ∈ Seeker.Lineage092.served92 C hr x := ⟨x,rfl,ad,run,met⟩
  have far : elapsed (depth b .recover) .first < height q := by
    rw [hq]
    cases b <;> decide
  have empty := (height102 C hr x y hy (depth b .recover) .first).1.1 p q far
  change (Seeker.Orbit101.room101 (depth b .recover) y).1.2 p q = TwoWaysGrid.zeroJ at empty
  rw [empty] at hp
  cases s <;> simp [TwoWays.secondOpen,MarkWorld.SideOpen,TwoWaysGrid.zeroJ] at hp

/-- The actual returned room has zero joint amplitude there at every first-way position. -/
theorem recoveredFieldZero (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x y : Room}
    (run : Executes step sameWord.val.2 x y) (ad : InClass C gTwo x sameWord.val)
    (met : satisfies C hr y) (b : Bool) (q : V3)
    (hq : height q = elapsed (depth b .onward) .first) (p : V3) :
    (finish b .recover y).1.2 p q = TwoWaysGrid.zeroJ := by
  have shut (s : Bool) : ¬ TwoWays.secondOpen s ((finish b .recover y).1.2 p q) := by
    intro present
    exact noMakeOnRecover C hc hr run ad met b q hq s ⟨_,_,⟨⟨p,present⟩,rfl⟩,rfl⟩
  have upper := shut true
  have lower := shut false
  generalize component : (finish b .recover y).1.2 p q = joint at upper lower ⊢
  obtain ⟨⟨a,c,d,e⟩,⟨f,g,h,i⟩⟩ := joint
  simp [TwoWays.secondOpen,MarkWorld.SideOpen] at upper lower
  simp [TwoWaysGrid.zeroJ,upper,lower]

theorem oppositeBlankAfter (m : Seeker.Contact.Memory) (b : Bool) (q : V3) {z : Room}
    (go : Executes step (test .first q) (finish b .onward (flatFinish m)) z) :
    z.1.1 (TiedGrid.wayRec false (0,0) q false) = false := by
  obtain ⟨_,⟨_,rfl⟩,rfl⟩ := go
  change Function.update (finish b .onward (flatFinish m)).1.1 (TiedGrid.wayRec false (0,0) q true) true
    (TiedGrid.wayRec false (0,0) q false) = false
  rw [Function.update_of_ne (by simp [TiedGrid.wayRec,TwoWaysGrid.recAt])]
  exact Fresh119.namedSidesBlank m b .onward q false

end Seeker.Probe119
