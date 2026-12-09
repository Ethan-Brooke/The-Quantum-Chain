/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks
title: Call 33 as amended: the quarter-turn variant of the grid half and the quarter-turn one world. Each way's links between places count quarter turns; each tick reads them as Sib's tick through links; a way turned place by place by quarter turns with its links turned to match; a one world state at even links; and the sign variant's links as quarter-turn links, odd being two
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 07:48 Pacific: "Yes", to "shall I rebuild the signed one world on the
 quarter turn, keeping the sign as its even case?". The note from Sib of 07:40, call 33 by math, and Sib's
 Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace (carried byte for byte). Def_APFOne_TheSignedOneWorldTheSignVariantAndTheWorldOfMarksJoined.
status: SUPPLIED definitions. The quarter-turn variant has the tied grid's records, fragments, bills and
 capacity; its state adds each way's links, one count of quarter turns for each axis and place; its ticks are
 Sib's ticks through links. The quarter-turn one world joins it with the world of marks as the one world
 joins the grid and the marks. At links of count nought it is the one world.
statement: in words.
 1. LinksQ, SQ: each way's links, and the quarter-turn variant's state.
 2. runsQ, actQ: its execution, the grid's with each tick read through its way's links.
 3. turnWay w g: way w turned at each place p by g p quarter turns.
 4. turnLinksAll g, turnLinksOf w g: the links that go with it, on every axis, for way w.
 5. gaugeQ w g: way w turned place by place, with its links turned to match.
 6. evenQ: a grid state with every link of count nought.
 7. ofSign, embS: the sign variant's links and states, an odd link read as two quarter turns.
 8. StQ, runsQO, actQO, stepQO, InClassQO: the quarter-turn one world and what can follow in it.
 9. gaugeQO, evenQO, embSO: the same on the quarter-turn one world.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Definitions.Def_APFOne_TheSignedOneWorldTheSignVariantAndTheWorldOfMarksJoined

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.Quarter


/-- 1. Each way's links: a count of quarter turns for each axis and each place, the link at `q` being the
one between `q` and the place ahead of it. -/
abbrev LinksQ : Type := Fin 3 → V3 → ZMod 4

abbrev SQ : Type := APFPaper6.TiedGrid.St × (LinksQ × LinksQ)

/-- 2. The quarter-turn variant's execution. -/
def runsQ {g h : APFPaper6.TiedGrid.Ctx} (f : APFPaper6.TiedGrid.Fr g h) (x : SQ) : Prop :=
  APFPaper6.TiedGrid.runs f x.1

def actQ : {g h : APFPaper6.TiedGrid.Ctx} → APFPaper6.TiedGrid.Fr g h → SQ → SQ
  | _, _, .tick1 c, x =>
      ((x.1.1, APFSib.Links.tickFirstThrough (c.1 + 1) (x.2.1 (c.1 + 1)) x.1.2), x.2)
  | _, _, .tick2 c, x =>
      ((x.1.1, APFSib.Links.tickSecondThrough (c.2 + 1) (x.2.2 (c.2 + 1)) x.1.2), x.2)
  | _, _, f, x => (APFPaper6.TiedGrid.act f x.1, x.2)

/-- 3. Way `w` turned at each place `p` by `g p` quarter turns. -/
def turnWay : Bool → (V3 → ZMod 4) → APFPaper6.TwoWaysGrid.JField → APFPaper6.TwoWaysGrid.JField
  | true, g, Ψ => APFSib.Links.turnFirstAtEach g Ψ
  | false, g, Ψ => APFSib.Links.turnSecondAtEach g Ψ

/-- 4. The links that go with it, on every axis. -/
def turnLinksAll (g : V3 → ZMod 4) (L : LinksQ) : LinksQ := fun k => APFSib.Links.turnLinks k g (L k)

def turnLinksOf : Bool → (V3 → ZMod 4) → LinksQ × LinksQ → LinksQ × LinksQ
  | true, g, L => (turnLinksAll g L.1, L.2)
  | false, g, L => (L.1, turnLinksAll g L.2)

/-- 5. Way `w` turned place by place, with its links turned to match. -/
def gaugeQ (w : Bool) (g : V3 → ZMod 4) (x : SQ) : SQ :=
  ((x.1.1, turnWay w g x.1.2), turnLinksOf w g x.2)

/-- 6. A grid state with every link of count nought. -/
def evenQ (x : APFPaper6.TiedGrid.St) : SQ := (x, (fun _ _ => 0, fun _ _ => 0))

/-- 7. The sign variant's links as quarter-turn links: an odd link is two quarter turns. -/
def ofSign (L : APFOne.Signed.Links) : LinksQ := fun k p => if L k p then 2 else 0

def embS (x : APFOne.Signed.SS) : SQ := (x.1, (ofSign x.2.1, ofSign x.2.2))

/-- 8. The quarter-turn one world. -/
abbrev StQ (g : APFOne.Ctx) : Type := SQ × APFMark.Words.St g.2

def runsQO : {g h : APFOne.Ctx} → APFOne.Fr g h → StQ g → Prop
  | _, _, .grid _ f, x => runsQ f x.1
  | _, _, .marks _ f, x => APFMark.Words.runs f x.2
  | _, _, .knockBoth _, _ => True

def actQO : {g h : APFOne.Ctx} → APFOne.Fr g h → StQ g → StQ h
  | _, _, .grid _ f, x => (actQ f x.1, x.2)
  | _, _, .marks _ f, x => (x.1, APFMark.Words.act f x.2)
  | _, _, .knockBoth _, x =>
      (((x.1.1.1, APFOne.turnField x.1.1.2), x.1.2),
        APFMark.Inside.knockFirst (APFMark.Inside.knockSecond x.2))

def stepQO : (g h : APFOne.Ctx) → APFOne.Fr g h → StQ g → StQ h → Prop :=
  fun _ _ f x y => runsQO f x ∧ y = actQO f x

noncomputable abbrev InClassQO (C : NNReal) : (g : APFOne.Ctx) → StQ g →
    APFPaper1.Continuation.WordFrom APFOne.Fr g → Prop :=
  APFPaper1.Continuation.Cont stepQO APFOne.resource APFOne.calibration (APFOne.cap C)

/-- 9. The same on the quarter-turn one world. -/
def gaugeQO (w : Bool) (g : V3 → ZMod 4) {c : APFOne.Ctx} (x : StQ c) : StQ c := (gaugeQ w g x.1, x.2)

def evenQO {c : APFOne.Ctx} (x : APFOne.St c) : StQ c := (evenQ x.1, x.2)

def embSO {c : APFOne.Ctx} (x : APFOne.Signed.StO c) : StQ c := (embS x.1, x.2)

end APFOne.Quarter
