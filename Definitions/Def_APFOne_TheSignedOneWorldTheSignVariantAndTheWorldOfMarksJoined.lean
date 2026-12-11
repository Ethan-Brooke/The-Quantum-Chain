/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheSignedOneWorldTheSignVariantAndTheWorldOfMarksJoined
title: Step 3 on the sign turn: the signed one world, the sign variant of the grid half and the world of marks joined as the one world joins the grid and the marks, with the one world's fragments, records, bills and capacity; a sign at a place; and a one world state at even links
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 07:13 Pacific: "Yes test c ... let's continue". Call 33 as advised: (c) typed
 first as a test; it held (this pass), so the variant builds on the sign turn. Step 3 of the plan of pass
 232: join the variant with the marks. Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld.
 Def_APFOne_TheSignVariantAWaysNumberTimesMinusOneAtAPlaceAndATickThatReadsSignedLinksBetweenPlaces.
status: SUPPLIED definitions. The signed one world has the one world's contexts, fragments, kept records,
 bills and capacity. Its state adds each way's links between places to the grid half, and its ticks read
 them. At even links it is the one world.
statement: in words.
 1. StO: a state of the sign variant and a state of the marks' context.
 2. runsO, actO, stepO, InClassO: the signed one world's execution and what can follow; a grid fragment
    runs and acts as in the sign variant, a fragment of the marks as in the marks, and the coupled step as
    in the one world.
 3. gaugeO w p: way w's number at p times minus one, with that way's links into and out of p flipped.
 4. evenO: a one world state with every link even.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheSignVariantAWaysNumberTimesMinusOneAtAPlaceAndATickThatReadsSignedLinksBetweenPlaces
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.Signed

/-- 1. A state of the signed one world. -/
abbrev StO (g : APFOne.Ctx) : Type := SS × APFMark.Words.St g.2

/-- 2. The signed one world's execution. -/
def runsO : {g h : APFOne.Ctx} → APFOne.Fr g h → StO g → Prop
  | _, _, .grid _ f, x => runsS f x.1
  | _, _, .marks _ f, x => APFMark.Words.runs f x.2
  | _, _, .knockBoth _, _ => True

def actO : {g h : APFOne.Ctx} → APFOne.Fr g h → StO g → StO h
  | _, _, .grid _ f, x => (actS f x.1, x.2)
  | _, _, .marks _ f, x => (x.1, APFMark.Words.act f x.2)
  | _, _, .knockBoth _, x =>
      (((x.1.1.1, APFOne.turnField x.1.1.2), x.1.2),
        APFMark.Inside.knockFirst (APFMark.Inside.knockSecond x.2))

def stepO : (g h : APFOne.Ctx) → APFOne.Fr g h → StO g → StO h → Prop :=
  fun _ _ f x y => runsO f x ∧ y = actO f x

noncomputable abbrev InClassO (C : NNReal) : (g : APFOne.Ctx) → StO g →
    APFPaper1.Continuation.WordFrom APFOne.Fr g → Prop :=
  APFPaper1.Continuation.Cont stepO APFOne.resource APFOne.calibration (APFOne.cap C)

/-- 3. Way `w`'s number at `p` times minus one, with that way's links into and out of `p` flipped. -/
def gaugeO (w : Bool) (p : V3) {g : APFOne.Ctx} (x : StO g) : StO g := (gaugeS w p x.1, x.2)

/-- 4. A one world state with every link even. -/
def evenO {g : APFOne.Ctx} (x : APFOne.St g) : StO g := (evenS x.1, x.2)

end APFOne.Signed
