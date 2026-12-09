/-
APFSib.PairTaut. Draft, not gated, not reviewed. Sib, session EthanBrooke-01WrrBvt, 2026-12-02.

Two words for the tied grid of Paper 6, for the check the author asked for at 19:45 Pacific: whether a step of
the world strains a held pair.

PairWhollyAt p u Ψ: the pair is wholly at place p on side u of the mark of the pair. That side is open there,
the other side is not open there, and no side of the mark of the pair is open at any other place.

NeitherWayOnASideAt p Ψ: at place p each way can gain either side of its present mark.

No input is named. These are model definitions on the tied grid. They are in no declared form.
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
