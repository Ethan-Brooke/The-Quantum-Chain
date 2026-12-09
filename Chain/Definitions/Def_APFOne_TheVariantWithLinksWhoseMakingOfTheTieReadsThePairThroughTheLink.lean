/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheVariantWithLinksWhoseMakingOfTheTieReadsThePairThroughTheLink
title: Call 31: a variant of the one world's grid with a link for each context and place, whose making of the tie reads and writes the pair through the link; a turn of a way at a place that turns the joint there and the links at that place
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 05:59 Pacific: "Proceed as advised - tee up calls first", taking call 31 of
 pass 229 as advised: a variant beside the one world whose making of the tie reads and writes the pair
 through the link, so that the one world's matched results stand. Def_APFPaper6_TheTieAsAWord (Fr, runs,
 act, pairRec). Def_APFPaper6_TheMarkOfThePair (madePairF, gainPair). Def_APFOne_TheTieWithLinksAWayTurnedOverAndThePairReadThroughALink
 (turnFirst, turnSecond).
status: SUPPLIED definitions at the level of the grid's fragments: what can run and what a fragment leaves.
 The links are part of the variant's state. This is not yet a world of the declared forms; that the
 declared forms hold in the variant is not checked here. The one world is unchanged.
statement: in words.
 1. SL: a grid state with a link for each context and place.
 2. turnField w p: the joint field with way w at place p turned over.
 3. turnL w p: that turn, with every link at place p turned over too; records untouched.
 4. runsL: a fragment can run in the variant; the making of the tie at a place on side u runs when the
    pair read through the link there can be gained at u; every other fragment as in the grid.
 5. actL: what a fragment leaves in the variant; the making of the tie keeps its record and gains the pair
    read through the link; every other fragment as in the grid, links untouched.
 6. occL: the variant's occupant, the one world's grid occupant with every link even.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFPaper6_TiedGridSourceData
import Definitions.Def_APFOne_TheTieWithLinksAWayTurnedOverAndThePairReadThroughALink

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.Linked

open APFPaper6.TiedGrid

/-- 1. A grid state with a link for each context and place. -/
abbrev SL : Type := APFPaper6.TiedGrid.St × (APFPaper6.TiedGrid.Ctx → V3 → Bool)

/-- 2. The joint field with way `w` (true: the first) at place `p` turned over. -/
def turnField (w : Bool) (p : V3) (Ψ : APFPaper6.TwoWaysGrid.JField) : APFPaper6.TwoWaysGrid.JField :=
  fun a b => if w then (if a = p then APFOne.TheRing.turnFirst (Ψ a b) else Ψ a b)
    else (if b = p then APFOne.TheRing.turnSecond (Ψ a b) else Ψ a b)

/-- 3. The turn, with every link at place `p` turned over too. -/
def turnL (w : Bool) (p : V3) (x : SL) : SL :=
  ((x.1.1, turnField w p x.1.2), fun c q => if q = p then !x.2 c q else x.2 c q)

/-- 4. What can run in the variant. -/
def runsL : {g h : Ctx} → Fr g h → SL → Prop
  | _, _, .mkPair c p u, x => APFPaper6.TwoWaysGrid.pairOpen (xor u (x.2 c p)) (x.1.2 p p)
  | _, _, f, x => runs f x.1

/-- 5. What a fragment leaves in the variant. -/
def actL : {g h : Ctx} → Fr g h → SL → SL
  | _, _, .mkPair c p u, x =>
    ((Function.update x.1.1 (pairRec c p u) true,
      APFPaper6.TwoWaysGrid.madePairF p (xor u (x.2 c p)) x.1.2), x.2)
  | _, _, f, x => (act f x.1, x.2)

/-- 6. The variant's occupant: the grid occupant with every link even. -/
def occL (p0 : V3) : SL := (APFPaper6.TiedGrid.occ p0, fun _ _ => false)

end APFOne.Linked
