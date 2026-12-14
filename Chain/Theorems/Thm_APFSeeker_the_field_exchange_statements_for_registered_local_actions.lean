/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_field_exchange_statements_for_registered_local_actions
title: Field exchange in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, FieldExchange146.lean and its original source and build records.
statement: Establishes field exchange results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheFieldExchangeForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFPaper6.TwoWaysGrid

namespace Seeker.Exchange146

theorem flipFlip (f : JField) : flipField (flipField f) = f := rfl

theorem flipTickFirst (k : Fin 3) (f : JField) :
    tickSecond k (flipField f) = flipField (tickFirst k f) := rfl

theorem flipTickSecond (k : Fin 3) (f : JField) :
    tickFirst k (flipField f) = flipField (tickSecond k f) := rfl

private theorem side (s : Bool) (j : TwoWays.Joint2) :
    TwoWays.secondOpen s (swapJ j) ↔ TwoWays.firstOpen s j := by
  obtain ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩ := j
  cases s <;> simp [TwoWays.secondOpen,TwoWays.firstOpen,MarkWorld.SideOpen,swapJ,Num4.mk.injEq] <;> tauto

theorem flipOpen (w : Bool) (p : V3) (s : Bool) (f : JField) :
    openAt (!w) p s (flipField f) ↔ openAt w p s f := by
  cases w
  · change (∃ q, TwoWays.firstOpen s (swapJ (f q p))) ↔ ∃ q, TwoWays.secondOpen s (f q p)
    exact exists_congr fun q => (side s (swapJ (f q p))).symm
  · exact exists_congr fun q => side s (f p q)

theorem flipMake (w : Bool) (p : V3) (s : Bool) (f : JField) :
    madeF (!w) p s (flipField f) = flipField (madeF w p s f) := by
  funext a b
  cases w <;> cases s <;> simp only [Bool.not_true,Bool.not_false,madeF,madeFirstF,madeSecondF,flipField]
    <;> split <;> rfl

theorem flipPairOpen (p : V3) (s : Bool) (f : JField) :
    openPairAt p s (flipField f) ↔ openPairAt p s f := by
  change gainPair s (swapJ (f p p)) ≠ zeroJ ↔ gainPair s (f p p) ≠ zeroJ
  have commute : gainPair s (swapJ (f p p)) = swapJ (gainPair s (f p p)) := by cases s <;> rfl
  rw [commute]
  exact not_congr ⟨fun e => congrArg swapJ e,fun e => congrArg swapJ e⟩

theorem flipPairMake (p : V3) (s : Bool) (f : JField) :
    madePairF p s (flipField f) = flipField (madePairF p s f) := by
  funext a b
  cases s <;> by_cases ha : a = p <;> by_cases hb : b = p <;>
    simp [madePairF,onlyAtJ,flipField,ha,hb] <;> rfl

theorem flipTurn (f : JField) : turnField (flipField f) = flipField (turnField f) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;> simp [turnField,flipField,turnJ,turnInPlace,uTurn,qmul,swapJ]

end Seeker.Exchange146
