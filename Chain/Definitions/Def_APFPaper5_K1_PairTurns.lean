/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K1_PairTurns
title: The relation of two records of a finite region as a fraction of its distinctions, and the turns of a pair of records
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: ordinary mathematics on Def_APFPaper5_K1_AlignmentCount (overlapOn) and Def_APFPaper5_K1_PairParity
 (holdStep). The kind of map in pairTurns is the kind the readings of a hold adopted on 2026-11-14 11:33 HST
 allow (RULING_hold_readings_2026-11-14). FOUNDATION_INPUTS is not consumed.
standing: two definitions. pairTurns is a supplied set of maps. No claim is made here that its members are
 admitted holds of any interface, or that a hold may act on one record of a pair and leave the other.
contents: relOfPair p is the overlap of the two records of p divided by the number of distinctions; it lies
 between -1 and 1. pairTurns D is the set of maps that leave the first record of a pair and act on the second
 by a rearrangement of the distinctions with some turned over.
-/
import Definitions.Def_APFPaper5_K1_PairParity
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
namespace APFPaper5.K1

/-- The relation of two records, as a fraction of the number of distinctions. -/
noncomputable def relOfPair {D : Type*} [Fintype D] (p : (D → Bool) × (D → Bool)) : ℝ :=
  overlapOn Finset.univ p.1 p.2 / (Fintype.card D : ℝ)

/-- Turns of a pair of records: the first is left, the second is rearranged with turn-overs. -/
def pairTurns (D : Type*) : Set ((D → Bool) × (D → Bool) → (D → Bool) × (D → Bool)) :=
  {F | ∃ (f : D → Bool) (sigma : D ≃ D), F = fun p => (p.1, holdStep f sigma p.2)}

end APFPaper5.K1
