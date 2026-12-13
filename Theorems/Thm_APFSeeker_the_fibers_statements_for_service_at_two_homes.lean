/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_the_fibers_statements_for_service_at_two_homes
title: Fibers in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Fibers145.lean and its original source and build records.
statement: A label supplementing the formal joint must distinguish three values at one fixed joint, even if it can be chosen differently for every launch.
-/
import Definitions.Def_APFSeeker_TheFibersForServiceAtTwoHomes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFOccupant.TwoOccupants (Joint knockA knockB oneI oneI_agrees knocks_square_to_minus_and_commute)

open Seeker.Pair083 (named83)

open Seeker.Owner145

namespace Seeker.Fibers145

theorem paid (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (p : Fin 3) (far : Bool) :
    InClass C gTwo (FirstPairRecord.start site b named83) ⟨gTwo,offered p far⟩ ↔
      chart p far = true ∧ (if far then 5 else 4) ≤ cap C gTwo := by
  fin_cases p <;> cases far
  · exact (homeAdmission C hc hr b true true).trans (by simp [chart])
  · exact (OwnerTrial141.native C hc hr b true).1.trans (by simp [chart])
  · exact (homeAdmission C hc hr b true false).trans (by simp [chart])
  · exact iff_of_false (mixedFar C hc hr b) (by simp [chart])
  · exact (homeAdmission C hc hr b false false).trans (by simp [chart])
  · exact (OwnerTrial141.native C hc hr b false).1.trans (by simp [chart])

/-- The full pair of possible admission answers identifies all three representatives. -/
theorem separates (p q : Fin 3) :
    (∀ far : Bool, chart p far = chart q far) ↔ p = q := by
  constructor
  · intro same
    have h := same true
    have k := same false
    fin_cases p <;> fin_cases q <;> simp [chart] at *
  · rintro rfl _
    rfl

/-- At the old four-key capacity the two repeated-coordinate histories still tie.
The fresh fifth key is the exact threshold for this pair of offers. -/
theorem threshold (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    (∀ p q : Fin 3, (∀ f : Bool,
      InClass C gTwo (FirstPairRecord.start site b named83) ⟨gTwo,offered p f⟩ ↔
      InClass C gTwo (FirstPairRecord.start site b named83) ⟨gTwo,offered q f⟩) → p = q) ↔
      5 ≤ cap C gTwo := by
  constructor
  · intro faithful
    by_contra below
    have impossible := faithful 0 2 (by
      intro f
      rw [paid C hc hr,paid C hc hr]
      cases f <;> simp [chart,below])
    exact (by decide : (0 : Fin 3) ≠ 2) impossible
  · intro budget p q eq
    apply (separates p q).mp
    intro f
    have h := eq f
    rw [paid C hc hr,paid C hc hr] at h
    have fits : (if f then 5 else 4) ≤ cap C gTwo := by
      cases f
      · exact (by norm_num : (4 : NNReal) ≤ 5).trans budget
      · exact budget
    simp only [fits,and_true] at h
    cases e : chart p f <;> cases e' : chart q f <;> simp_all

theorem singleFiber (p : Fin 3) (z : GaussianInt) :
    endpoint p z = APFOccupant.TwoOccupants.neg (oneI z) := by
  obtain ⟨aa,bb,_⟩ := knocks_square_to_minus_and_commute (oneI z)
  fin_cases p
  · exact aa
  · change knockB (knockA (oneI z)) = _
    rw [oneI_agrees]
    exact bb
  · exact bb

/-- A label supplementing the formal joint must distinguish three values at one fixed joint,
even if it can be chosen differently for every launch. -/
theorem labelInjective {L : Type*} (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (five : 5 ≤ cap C gTwo) (b : Bool) (z : GaussianInt)
    (label : Fin 3 → L) (read : Joint → L → Bool → Prop)
    (faithful : ∀ p f, read (endpoint p z) (label p) f ↔
      InClass C gTwo (FirstPairRecord.start site b named83) ⟨gTwo,offered p f⟩) :
    Function.Injective label := by
  intro p q h
  apply (threshold C hc hr b).mpr five p q
  intro f
  rw [← faithful,← faithful,singleFiber,singleFiber,h]

theorem noBinarySupplement (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (five : 5 ≤ cap C gTwo) (b : Bool) (z : GaussianInt) :
    ¬ ∃ (label : Fin 3 → Bool) (read : Joint → Bool → Bool → Prop),
      ∀ p f, read (endpoint p z) (label p) f ↔
        InClass C gTwo (FirstPairRecord.start site b named83) ⟨gTwo,offered p f⟩ := by
  rintro ⟨label,read,faithful⟩
  have count := Fintype.card_le_of_injective label (labelInjective C hc hr five b z label read faithful)
  simp at count

end Seeker.Fibers145
