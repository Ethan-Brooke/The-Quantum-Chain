/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFB07Target_PaperZerosToyInterfaceTwoBitsAndTheirParity
title: Paper 0's own toy interface: four states, three distinctions reading the two bits and their parity, costs 1, 1 and 2, capacity 2, with the target both bits or the parity
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Paper 0 v6.2.56 (pinned), lines 3408 to 3421: the substrate {00, 01, 10, 11}; d1 reads the
 first bit, d2 the second, d12 their parity; costs 1, 1 and 2; capacity 2; "If the target representation rho requires
 preserving two independent local distinctions, PLEC's argmin locates {d1, d2} ...; if the target requires only
 global parity, PLEC locates {d12}". The floor is set at 1 here; the toy states no floor, and the paper's executable
 witness of the same shape uses 1.
status: SUPPLIED. Test data for the forms of the definition node on A2 and BW over target families. Distinction 0 is
 d1, 1 is d2, 2 is d12. Costs are whole numbers.
statement: in words.
 1. toyRead: distinction 0 reads the first bit, 1 the second, 2 their parity.
 2. toyEps: costs 1, 1 and 2.
 3. toyBits: the interface with the target both bits.
 4. toyParity: the interface with the target the parity alone.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB07Target_A2OverFamiliesThatSettleExactlyTheTargetAndBWAsTheCountermodelsNegationWithRegimeRsSelection
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace APFB07Target

/-- 1. How the three distinctions read the four states. -/
def toyRead : Fin 3 → Bool × Bool → Bool
  | 0, s => s.1
  | 1, s => s.2
  | 2, s => xor s.1 s.2

/-- 2. The costs. -/
def toyEps : Fin 3 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2

/-- 3. The target is both bits. -/
abbrev toyBits : Interface ℕ where
  State := Bool × Bool
  Dist := Fin 3
  read := toyRead
  eps := toyEps
  floor := 1
  cap := 2
  Target := Bool × Bool
  target := id

/-- 4. The target is the parity alone. -/
abbrev toyParity : Interface ℕ where
  State := Bool × Bool
  Dist := Fin 3
  read := toyRead
  eps := toyEps
  floor := 1
  cap := 2
  Target := Bool
  target := fun s => xor s.1 s.2

end APFB07Target
