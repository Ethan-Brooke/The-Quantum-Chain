/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_K1_Moves
title: "Something moves" on the records of a finite region, in two parts, and the quarter turn of one pair of distinctions
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: sentence IV of NOTE_derivation_pass_35_2026-11-13 ("a hold takes the record one opposition away and two
 steps on the record is not where it was"), a NAMED hypothesis of the K layer; it is not in FOUNDATION_INPUTS
 at revision 2026-11-14.1 and is not an adopted reading. Paper 5 Supplement v7.33:1565-1583 (a relative loop
 is not the identity when a supplied recombination readout tells two paths apart) and 1720-1723 (a pair
 {I, -I} moves but gives no quarter turn) are the statements it stands in for in the count model.
standing: three definitions. MovesOneAway and TwoStepsNotBack are the two parts of sentence IV, typed on the
 records of a region. quarterOn is a map, not a claim.
contents: MovesOneAway g: every record and its image under g have overlap equal to the number of distinctions
 less two, that is, they are opposed on exactly one distinction. TwoStepsNotBack g: no record is where it was
 after two steps. quarterOn d1 d2: d1 comes to read what d2 read, turned over; d2 comes to read what d1 read;
 every other distinction is left as it was.
-/
import Definitions.Def_APFPaper5_K1_PairParity
import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false
namespace APFPaper5.K1

/-- The step takes every record exactly one opposition away. -/
def MovesOneAway {D : Type*} [Fintype D] (g : (D → Bool) → D → Bool) : Prop :=
  ∀ v : D → Bool, overlapOn Finset.univ v (g v) = ((Finset.univ : Finset D).card : ℝ) - 2

/-- Two steps never bring a record back to where it was. -/
def TwoStepsNotBack {D : Type*} (g : (D → Bool) → D → Bool) : Prop :=
  ∀ v : D → Bool, g (g v) ≠ v

/-- The quarter turn of the pair (d1, d2). -/
def quarterOn {D : Type*} [DecidableEq D] (d1 d2 : D) : (D → Bool) → D → Bool :=
  holdStep (Function.update (fun _ => false) d1 true) (Equiv.swap d1 d2)

end APFPaper5.K1
