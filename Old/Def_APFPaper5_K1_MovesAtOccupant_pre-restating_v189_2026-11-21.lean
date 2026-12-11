/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K1_MovesAtOccupant
title: "Something moves" as said of the record held: one opposition away at one moment; and "through its whole range": the history reaches the opposite record
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's ruling of 2026-11-14 15:41 HST, "Proceed as advised"
 (RULING_moves_said_of_the_occupant_2026-11-14), on sentence IV of NOTE_derivation_pass_35_2026-11-13; the
 relation sentence adopted on 2026-11-13 10:46 HST ("through its whole range and back"). Paper 5 Supplement
 v7.33:1565-1583 (that a held family moves is a supplied premise there). FOUNDATION_INPUTS is not consumed.
standing: two NAMED HYPOTHESES of the K layer in the ADOPTED READING of 15:41 HST. Neither is a declared input
 and neither is derived. Def_APFPaper5_K1_Moves (MovesOneAway, TwoStepsNotBack: said of every record) is kept
 as the stronger form; it is no longer the reading of sentence IV.
contents: MovesOneAwayAt g v0: the step takes the record v0 exactly one opposition away. ReachesOpposite g
 v0: after some number of steps the record is on the other side of every distinction.
-/
import Definitions.Def_APFPaper5_K1_AlignmentCount
import Definitions.Def_APFPaper5_K1_RegionSymmetries

set_option autoImplicit false
namespace APFPaper5.K1

/-- The step takes the record held exactly one opposition away. -/
def MovesOneAwayAt {D : Type*} [Fintype D] (g : (D → Bool) → D → Bool) (v0 : D → Bool) : Prop :=
  overlapOn Finset.univ v0 (g v0) = ((Finset.univ : Finset D).card : ℝ) - 2

/-- The history of the record held reaches the opposite record. -/
def ReachesOpposite {D : Type*} (g : (D → Bool) → D → Bool) (v0 : D → Bool) : Prop :=
  ∃ m : ℕ, g^[m] v0 = opposite v0

end APFPaper5.K1
