/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheVariantsStepAndWhatCanFollowInIt
title: Step 1 of building the variant as a world: the variant's step on its own states, and what can follow in it, with the grid's records, bills and capacity
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 06:18 Pacific: "Proceed", to step 1 of the plan in this seat's note of pass 231
 (source data for the variant on its own state). A direction. No ruling. Def_APFPaper1_ContinuationWords
 (Executes, Cont, WordFrom). Def_APFPaper6_TheTieAsAWord (Fr, resource, calibration, cap).
 Def_APFOne_TheVariantWithLinksWhoseMakingOfTheTieReadsThePairThroughTheLink (SL, runsL, actL).
status: SUPPLIED definitions. The variant here is of the grid half of the one world, the half that holds
 the tie; joining it with the marks as the one world joins them is a later step. Records, what a word keeps,
 its bill and the capacity are the grid's own.
statement: in words.
 1. RawL: the variant's states, for every grid context.
 2. stepL: a fragment runs in the variant and leaves what actL says.
 3. InClassL: the words that can follow a state in the variant at a bill no more than capacity C.
 4. evenAt: a grid state with every link even.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheVariantWithLinksWhoseMakingOfTheTieReadsThePairThroughTheLink

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.Linked

/-- 1. The variant's states, for every grid context. -/
abbrev RawL : APFPaper6.TiedGrid.Ctx → Type := fun _ => SL

/-- 2. The variant's step. -/
def stepL : (g h : APFPaper6.TiedGrid.Ctx) → APFPaper6.TiedGrid.Fr g h → RawL g → RawL h → Prop :=
  fun _ _ f x y => runsL f x ∧ y = actL f x

/-- 3. What can follow a state in the variant, at a bill no more than capacity `C`. -/
abbrev InClassL (C : NNReal) : (g : APFPaper6.TiedGrid.Ctx) → RawL g →
    APFPaper1.Continuation.WordFrom APFPaper6.TiedGrid.Fr g → Prop :=
  APFPaper1.Continuation.Cont stepL APFPaper6.TiedGrid.resource APFPaper6.TiedGrid.calibration
    (APFPaper6.TiedGrid.cap C)

/-- 4. A grid state with every link even. -/
def evenAt (x : APFPaper6.TiedGrid.St) : SL := (x, fun _ _ => false)

end APFOne.Linked
