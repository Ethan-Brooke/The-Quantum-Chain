/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_the_earliest_statements_for_field_readings_on_the_two_link_sources
title: Earliest in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Earliest144.lean and its original source and build records.
statement: Among the uninterrupted first-way flight cuts, four is the least index at which the original projected rooms differ for these two named geometries.
-/
import Definitions.Def_APFSeeker_TheEarliestForFieldReadingsOnTheTwoLinkSources

set_option autoImplicit false

namespace Seeker.Earliest144

open APFOne APFOne.Quarter APFPaper6.TurnRule3

open Seeker.Native142 (value next axis radius inside outside combine)

open Seeker.Trial142 (reached)

private theorem anchor (A : PlanarTrial142.Flux) (y z : ℤ) :
    Patterns139.links A 1 ⟨0,y,z⟩ = 0 := by
  simp [Patterns139.links,Patterns139.primitive]

/-- The first step only reaches the x=0 plane. There both y-link presentations
use the zero anchor. The initial field is the exact same native service seed. -/
private theorem first (A B : PlanarTrial142.Flux) :
    value (Patterns139.links A) 1 = value (Patterns139.links B) 1 := by
  funext p
  by_cases h : inside (radius 1) p
  · rcases p with ⟨x,y,z⟩
    change -0 ≤ x ∧ x ≤ 0 ∧ -1 ≤ y ∧ y ≤ 1 ∧ -0 ≤ z ∧ z ≤ 0 at h
    have e : x = 0 := by omega
    subst x
    change combine (Patterns139.links A 1 ⟨0,y-1,z⟩) (-(Patterns139.links A 1 ⟨0,y,z⟩)) _ _ =
           combine (Patterns139.links B 1 ⟨0,y-1,z⟩) (-(Patterns139.links B 1 ⟨0,y,z⟩)) _ _
    rw [anchor,anchor,anchor,anchor]
    rfl
  · exact (outside _ 1 p h).trans (outside _ 1 p h).symm

private theorem advance (A B : PlanarTrial142.Flux) (n : Nat) (zeroAxis : axis n ≠ 1)
    (before : value (Patterns139.links A) n = value (Patterns139.links B) n) :
    value (Patterns139.links A) (n+1) = value (Patterns139.links B) (n+1) := by
  funext p
  change next _ _ (value (Patterns139.links A) n) p =
    next _ _ (value (Patterns139.links B) n) p
  rw [before]
  simp [next,Patterns139.links,zeroAxis]

private theorem throughThree (A B : PlanarTrial142.Flux) (n : Nat) (hn : n ≤ 3) :
    value (Patterns139.links A) n = value (Patterns139.links B) n := by
  have h₁ := first A B
  have h₂ := advance A B 1 (by decide) h₁
  have h₃ := advance A B 2 (by decide) h₂
  interval_cases n
  · rfl
  · exact h₁
  · exact h₂
  · exact h₃

/-- For the served original seed this holds on the full anchored planar class. -/
theorem beforeFour (A B : PlanarTrial142.Flux) (n : Nat) (hn : n < 4) (k : Fin 2) :
    room n (Patterns139.links A) k = room n (Patterns139.links B) k := by
  have ca := Trial142.carried n (Trial143.serviceEnd (Patterns139.links A) k)
  have cb := Trial142.carried n (Trial143.serviceEnd (Patterns139.links B) k)
  unfold room
  apply Prod.ext
  · apply Prod.ext
    · exact ca.1.trans cb.1.symm
    · change (reached n (TrialField140.liftRoom _ (Trial142.served k))).1.1.2 =
        (reached n (TrialField140.liftRoom _ (Trial142.served k))).1.1.2
      rw [Trial142.physicalField,Trial142.physicalField]
      exact congrArg Native142.slice (throughThree A B n (by omega))
  · exact ca.2.1.trans cb.2.1.symm

/-- Among the uninterrupted first-way flight cuts, four is the least index
at which the original projected rooms differ for these two named geometries. -/
theorem firstDifference (r s : Bool) (k : Fin 2) :
    IsLeast {n : Nat | room n (Sides143.table false r) k ≠ room n (Sides143.table true s) k} 4 := by
  constructor
  · intro e
    have eqField := congrArg (fun data => data.1.2) e
    have eqSame := congrArg Upstream144.same eqField
    have yes := (Upstream144.sourceClass true s k).mpr rfl
    have no := (Upstream144.sourceClass false r k).mp (eqSame.mpr yes)
    exact Bool.noConfusion no
  · intro n h
    change room n (Sides143.table false r) k ≠ room n (Sides143.table true s) k at h
    by_contra! hn
    exact h (beforeFour (Global143.pattern r) (Tube143.pattern s) n hn k)

end Seeker.Earliest144
