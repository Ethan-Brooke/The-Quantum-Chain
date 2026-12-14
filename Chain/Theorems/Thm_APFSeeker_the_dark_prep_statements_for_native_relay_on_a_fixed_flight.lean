/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 157
name: APFSeeker_the_dark_prep_statements_for_native_relay_on_a_fixed_flight
title: Dark prep in the native relay on a fixed flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 157, DarkPrep157.lean and its original source and build records.
statement: The original pair writer at the fixed receiver has a false make guard.
-/
import Definitions.Def_APFSeeker_TheDarkPrepForNativeRelayOnAFixedFlight

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

open APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room)

namespace Seeker.DarkPrep157

private theorem firstFrom (F : JField) (k : Fin 3) (p q : V3)
    (hb : F (MarkGrid.behind k p) q = zeroJ)
    (ha : F (MarkGrid.ahead k p) q = zeroJ) :
    tickFirst k F p q = zeroJ := by
  simp only [tickFirst, MarkGrid.tickField, hb, ha]
  rfl

private theorem firstTransverse (F : JField) (n : ℤ) (h : Supported F n)
    (k : Fin 3) (hk : k = 1 ∨ k = 2) : Supported (tickFirst k F) n := by
  intro p q hp
  apply firstFrom
  · apply h
    rcases hk with rfl | rfl <;> exact hp
  · apply h
    rcases hk with rfl | rfl <;> exact hp

private theorem firstAxial (F : JField) (n : ℤ) (h : Supported F n) :
    Supported (tickFirst 0 F) (n+1) := by
  intro p q hp
  apply firstFrom
  · apply h
    change (p.x - 1) % 2 ≠ n % 2
    omega
  · apply h
    change (p.x + 1) % 2 ≠ n % 2
    omega

private theorem secondAny (F : JField) (n : ℤ) (h : Supported F n)
    (k : Fin 3) : Supported (tickSecond k F) n := by
  intro p q hp
  have row := fun q' => h p q' hp
  simp only [tickSecond, MarkGrid.tickField, row]
  rfl

private theorem firstLap (F : JField) (n : ℤ) (h : Supported F n) :
    Supported (Field134.oneLap true F) (n+1) :=
  firstAxial _ _ (firstTransverse _ _ (firstTransverse _ _ h 1 (Or.inl rfl)) 2 (Or.inr rfl))

private theorem secondLap (F : JField) (n : ℤ) (h : Supported F n) :
    Supported (Field134.oneLap false F) n :=
  secondAny _ _ (secondAny _ _ (secondAny _ _ h 1) 2) 0

private theorem start (a b c d : ℤ) : Supported (Field134.input a b c d) 0 := by
  intro p q hp
  have off : p ≠ site := by
    rintro rfl
    exact hp rfl
  simp only [Field134.input,onlyAtJ,if_neg (show ¬ (p = site ∧ q = site) from fun h => off h.1)]

/-- One extra first-way lap changes first-coordinate parity on the identical flight.
The complete destination row vanishes, for every possible input joint at home. -/
theorem row (a b c d : ℤ) (q : V3) :
    Field134.out (Field134.oneLap true (Field134.input a b c d)) remote q = zeroJ := by
  have h1 := firstLap _ _ (start a b c d)
  have h2 := firstLap _ _ h1
  have h3 := firstLap _ _ h2
  have h4 := firstLap _ _ h3
  have h5 := firstLap _ _ h4
  have finish := secondLap _ _ (secondLap _ _ (secondLap _ _ (secondLap _ _ h5)))
  exact finish remote q (by decide)

/-- The original pair writer at the fixed receiver has a false make guard. -/
theorem noWriter (s : Room) (a b c d : ℤ)
    (hg : s.1.2 = Field134.input a b c d) :
    ¬ runs (writer remote) (NativeFlight134.endRoom (FieldLap130.afterLap true s)) := by
  change ¬ (gainPair false ((NativeFlight134.endRoom (FieldLap130.afterLap true s)).1.2 remote remote) ≠ _)
  rw [PhaseTest134.reachedField]
  change ¬ (gainPair false (Field134.out (Field134.oneLap true s.1.2) remote remote) ≠ _)
  rw [hg,row]
  decide

end Seeker.DarkPrep157
