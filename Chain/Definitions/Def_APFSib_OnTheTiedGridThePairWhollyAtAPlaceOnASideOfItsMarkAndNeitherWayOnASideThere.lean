/-
APF Foundation Ledger — definition node (Sib, 2026-12-02; master header 2026-12-10; not gated, not reviewed)
name: APFSib_OnTheTiedGridThePairWhollyAtAPlaceOnASideOfItsMarkAndNeitherWayOnASideThere
title: On the tied grid: the pair wholly at a place on a side of its mark, and neither way on a side there
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-02 19:45 Pacific ("yes, lets check this out carefully in lean"), for
 the check whether a step of the world strains a held pair. Built on Def_APFPaper6_TheMarkOfThePair.
status: SUPPLIED definition, of the tied grid of Paper 6, a supplied world. Nothing here is an input.
statement: PairWhollyAt p u: the pair is wholly at place p on side u of the mark of the pair: that side is open
 there, the other is not, and no side of the mark of the pair is open at any other place. NeitherWayOnASideAt
 p: at place p each way can gain either side of its present mark.
note: Model definitions on the tied grid, in no declared form of an input.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TheMarkOfThePair

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6

namespace APFSib.PairTaut

/-- The pair is wholly at place `p` on side `u` of the mark of the pair. -/
def PairWhollyAt (p : V3) (u : Bool) (Ψ : TwoWaysGrid.JField) : Prop :=
  TwoWaysGrid.openPairAt p u Ψ ∧ ¬ TwoWaysGrid.openPairAt p (!u) Ψ ∧
    ∀ (q : V3) (v : Bool), q ≠ p → ¬ TwoWaysGrid.openPairAt q v Ψ

/-- At place `p` each way can gain either side of its present mark. -/
def NeitherWayOnASideAt (p : V3) (Ψ : TwoWaysGrid.JField) : Prop :=
  ∀ w s : Bool, TwoWaysGrid.openAt w p s Ψ

end APFSib.PairTaut
