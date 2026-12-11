/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_MakingsAsEffectsAndK1AtTheCornersOfAJoint
title: A making as an effect for a score (its own adjoint), the unit of each corner of a joint, and a score that agrees with K1's ruled score at the four corners
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 08:41 Pacific: "proceed", to the next step of
 NOTE_from_Sib_the_K2_hinge_typed_…_2026-11-27, section 5: whether the product rule on a joint can be had from what
 is on file. Built on Def_APFSib_AScoreOnWhatIsHeldAtAPlaceAndWhatK1SaysOfIt.
status: SUPPLIED definitions on the grid's numbers at one place. Nothing is derived from the inputs.
statement: in words.
 1. MakingsAreEffects4 G: each making of a way (partOn s) is its own adjoint for the score form4 G, as an
    effect is in Paper 5's Q3A (an effect is a self-adjoint element).
 2. MakingsAreEffects8 G: each making of either way on a joint (gainFirst s, gainSecond s) is its own adjoint
    for the score form8 G.
 3. cornerUnit c: the unit joint at corner c, the first way on side c.1 and the second on side c.2.
 4. AgreesWithK1AtTheCorners8 G eps: at every two corners the score is K1's ruled score of their recorded
    classes (tableForm of fourTable eps on cornerClass).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFSib_AScoreOnWhatIsHeldAtAPlaceAndWhatK1SaysOfIt

set_option autoImplicit false

namespace APFSib.Score

open APFPaper6.TurnRule3

/-- 1. Each making of a way is its own adjoint for the score. -/
def MakingsAreEffects4 (G : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ (s : Bool) (q q' : Num4),
    form4 G (APFPaper6.MarkWorld.partOn s q) q' = form4 G q (APFPaper6.MarkWorld.partOn s q')

/-- 2. Each making of either way on a joint is its own adjoint for the score. -/
def MakingsAreEffects8 (G : Fin 8 → Fin 8 → ℝ) : Prop :=
  ∀ (s : Bool) (J J' : APFPaper6.TwoWays.Joint2),
    form8 G (APFPaper6.TwoWays.gainFirst s J) J' = form8 G J (APFPaper6.TwoWays.gainFirst s J') ∧
      form8 G (APFPaper6.TwoWays.gainSecond s J) J' = form8 G J (APFPaper6.TwoWays.gainSecond s J')

/-- 3. The unit joint at a corner. -/
def cornerUnit : Bool × Bool → APFPaper6.TwoWays.Joint2
  | (true, true) => (⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | (true, false) => (⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩)
  | (false, true) => (⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩)
  | (false, false) => (⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩)

/-- 4. At every two corners the score is K1's ruled score of their recorded classes. -/
def AgreesWithK1AtTheCorners8 (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ) : Prop :=
  ∀ c c' : Bool × Bool, form8 G (cornerUnit c) (cornerUnit c') =
    APFPaper5.K1.tableForm (fourTable eps) (cornerClass c.1 c.2) (cornerClass c'.1 c'.2)

end APFSib.Score
