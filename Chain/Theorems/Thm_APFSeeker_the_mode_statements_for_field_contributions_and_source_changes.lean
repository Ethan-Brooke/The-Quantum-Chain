/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_the_mode_statements_for_field_contributions_and_source_changes
title: Mode in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Mode158.lean and its original source and build records.
statement: Theorems for mode on the stated source domain.
-/
import Definitions.Def_APFSeeker_TheModeForFieldContributionsAndSourceChanges

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

open APFOne.TicksBeforePair (site)

open Seeker.Signal152 (delivered)

open Seeker.TwoHomes145 (remote)

open Seeker.Field134 (oneLap laps)

namespace Seeker.Mode158

private theorem actual (n : Fin 4) (sender side : Bool) :
    reached n sender side = update side (Field134.input 0 (-4) 0 4) := by
  have fieldLap (s : Seeker.Dispatch.Room) (u : Bool) :
      (FieldLap130.afterLap u s).1.2 = oneLap u s.1.2 := by cases u <;> rfl
  unfold reached Clock158.arrival Clock158.cut update
  rw [PhaseTest134.reachedField,fieldLap,fieldLap,Relay157.sourceField]

private theorem lapInj (side : Bool) : Function.Injective (oneLap side) := by
  cases side with
  | true =>
    exact (a_record_of_the_rule_for_the_first_way_is_one_to_one 0).comp
      ((a_record_of_the_rule_for_the_first_way_is_one_to_one 2).comp
        (a_record_of_the_rule_for_the_first_way_is_one_to_one 1))
  | false =>
    exact (a_record_of_the_rule_for_the_second_way_is_one_to_one 0).comp
      ((a_record_of_the_rule_for_the_second_way_is_one_to_one 2).comp
        (a_record_of_the_rule_for_the_second_way_is_one_to_one 1))

private theorem lapsInj (side : Bool) (k : ℕ) : Function.Injective (laps side k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ _ ih => exact (lapInj side).comp ih

private theorem lapEmpty (side : Bool) : oneLap side empty = empty := by
  cases side <;> funext p q <;> rfl

private theorem lapsEmpty (side : Bool) (k : ℕ) : laps side k empty = empty := by
  induction k with
  | zero => rfl
  | succ _ ih => exact (congrArg (oneLap side) ih).trans (lapEmpty side)

private theorem updateEmpty (side : Bool) : update side empty = empty := by
  simp only [update,Field134.out,lapEmpty,lapsEmpty]

theorem mobile (n : Fin 4) (sender side : Bool) : reached n sender side ≠ empty := by
  rw [actual,← updateEmpty side]
  apply (Function.Injective.ne ((lapsInj false 4).comp ((lapsInj true 4).comp
    ((lapInj side).comp (lapInj true)))))
  intro eq
  have atHome := congrFun (congrFun eq site) site
  exact (by decide : (⟨0,0,0,-4⟩,⟨0,4,0,0⟩) ≠ zeroJ) atHome

/-- Somewhere off the dark receiver's first-coordinate site there remains a
nonzero joint. This is an amplitude statement about the reached field. -/
theorem offReceiver (n : Fin 4) (sender : Bool) :
    ∃ p q, p ≠ remote ∧ reached n sender false p q ≠ zeroJ := by
  by_contra! none
  apply mobile n sender false
  funext p q
  by_cases atRemote : p = remote
  · subst p
    exact Clock158.darkRow n sender q
  · exact none p q atRemote

private theorem firstFrom (F : JField) (k : Fin 3) (p q : V3)
    (hb : F (MarkGrid.behind k p) q = zeroJ)
    (ha : F (MarkGrid.ahead k p) q = zeroJ) : tickFirst k F p q = zeroJ := by
  simp only [tickFirst, MarkGrid.tickField, hb, ha]
  rfl

private theorem firstTransverse (F : JField) (j : ℤ) (h : supported F j)
    (k : Fin 3) (hk : k = 1 ∨ k = 2) : supported (tickFirst k F) j := by
  intro p q hp
  apply firstFrom
  · apply h
    rcases hk with rfl | rfl <;> exact hp
  · apply h
    rcases hk with rfl | rfl <;> exact hp

private theorem firstX (F : JField) (j : ℤ) (h : supported F j) :
    supported (tickFirst 0 F) (j + 1) := by
  intro p q hp
  apply firstFrom
  · apply h
    change (p.x - 1) % 2 ≠ j % 2
    omega
  · apply h
    change (p.x + 1) % 2 ≠ j % 2
    omega

private theorem secondAny (F : JField) (j : ℤ) (h : supported F j)
    (k : Fin 3) : supported (tickSecond k F) j := by
  intro p q hp
  have row := fun q' => h p q' hp
  simp only [tickSecond, MarkGrid.tickField, row]
  rfl

private theorem firstLap (j : ℤ) (F : JField) (h : supported F j) :
    supported (oneLap true F) (j + 1) :=
  firstX _ _ (firstTransverse _ _ (firstTransverse _ _ h 1 (Or.inl rfl)) 2 (Or.inr rfl))

private theorem secondLap (j : ℤ) (F : JField) (h : supported F j) :
    supported (oneLap false F) j :=
  secondAny _ _ (secondAny _ _ (secondAny _ _ h 1) 2) 0

private theorem afterOut (j : ℤ) (F : JField) (h : supported F j) :
    supported (Field134.out F) (j+4) := by
  rw [show j + 4 = j + 1 + 1 + 1 + 1 by omega]
  exact secondLap _ _ (secondLap _ _ (secondLap _ _ (secondLap _ _
    (firstLap _ _ (firstLap _ _ (firstLap _ _ (firstLap _ _ h)))))))

private theorem initialSupport : supported (Field134.input 0 (-4) 0 4) 0 := by
  intro p q hp
  have away : ¬ (p = site ∧ q = site) := by
    rintro ⟨rfl,rfl⟩
    exact hp rfl
  simp only [Field134.input,onlyAtJ,if_neg away]

/-- The first waypoint's x parity is opposite on the two complete fields. -/
theorem parity (n : Fin 4) (a b : Bool) :
    supported (reached n a true) 6 ∧ supported (reached n b false) 5 := by
  rw [actual,actual]
  have once := firstLap _ _ initialSupport
  exact ⟨afterOut _ _ (firstLap _ _ once),afterOut _ _ (secondLap _ _ once)⟩

theorem disjoint (n : Fin 4) (a b : Bool) (p q : V3) :
    reached n a true p q = zeroJ ∨ reached n b false p q = zeroJ := by
  obtain ⟨even,odd⟩ := parity n a b
  by_cases e : p.x % 2 = 0
  · right
    exact odd p q (by omega)
  · left
    exact even p q (by omega)

private theorem scaleEmpty (z : ℤ × ℤ) : APFOne.CornerScalar.joint z zeroJ = zeroJ := by
  apply Prod.ext <;> apply Num4.ext <;>
    simp [APFOne.CornerScalar.joint,APFOne.CornerScalar.num,TwoWays.cmul,zeroJ]

private theorem separated {F G : JField} (nz : G ≠ empty)
    (sep : ∀ p q, F p q = zeroJ ∨ G p q = zeroJ)
    (localMap : V3 → V3 → TwoWays.Joint2 → TwoWays.Joint2)
    (preserve : ∀ p q, localMap p q zeroJ = zeroJ) :
    (fun p q => localMap p q (F p q)) ≠ G := by
  intro eq
  apply nz
  funext p q
  rcases sep p q with h | h
  · have same := congrFun (congrFun eq p) q
    change localMap p q (F p q) = G p q at same
    exact same.symm.trans ((congrArg _ h).trans (preserve p q))
  · exact h

/-- Sites remain fixed. Any change of coordinates inside each local joint
that preserves the zero joint cannot exchange these two traveling fields. -/
theorem noLocalMap (n : Fin 4) (a b : Bool)
    (localMap : V3 → V3 → TwoWays.Joint2 → TwoWays.Joint2)
    (preserve : ∀ p q, localMap p q zeroJ = zeroJ) :
    (fun p q => localMap p q (reached n a true p q)) ≠ reached n b false ∧
    (fun p q => localMap p q (reached n b false p q)) ≠ reached n a true :=
  ⟨separated (mobile n b false) (disjoint n a b) localMap preserve,
    separated (mobile n a true) (fun p q => (disjoint n a b p q).symm) localMap preserve⟩

theorem noGlobalGain (n : Fin 4) (a b : Bool) (z : ℤ × ℤ) :
    APFOne.CornerScalar.field z (reached n a true) ≠ reached n b false ∧
    APFOne.CornerScalar.field z (reached n b false) ≠ reached n a true :=
  noLocalMap n a b (fun _ _ => APFOne.CornerScalar.joint z) (fun _ _ => scaleEmpty z)

end Seeker.Mode158
