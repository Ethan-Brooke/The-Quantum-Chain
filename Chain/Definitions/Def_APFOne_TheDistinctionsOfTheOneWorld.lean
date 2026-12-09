/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_TheDistinctionsOfTheOneWorld
title: The distinctions of the one world: each grid reading of the grid's half, read at the grid's context, and the side of each place of the marks' half
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 19:11 Pacific time: "Excellent - proceed. Let’s take time along the
 way to identify more cross ties between the worlds that we can use to make it more robust". A direction.
 No ruling. The distinctions are each world's own: APFPaper6.TiedGrid.Delta (a reading of a record) and
 APFMark.Inside.Delta (the side of a place).
status: SUPPLIED definitions. A choice: the one world's distinctions are exactly the two worlds'
 distinctions, each read off its own half; no distinction of the one world reads both halves. No declared
 input is consumed.
statement: gridSide; marksSide; Delta; Dist.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld

set_option autoImplicit false

namespace APFOne

/-- A grid reading, read off the grid's half, at the grid's context. -/
def gridSide (g : Ctx) (d : APFPaper6.TiedGrid.Dn) : St g → Bool :=
  fun x => APFPaper6.TiedGrid.readSide g.1 d x.1

/-- The side of a place of the marks, read off the marks' half. -/
def marksSide (g : Ctx) (i : Fin (g.2.dims.1 + 1)) : St g → Bool :=
  fun x => APFMark.Inside.sideAt g.2.dims g.2.content i x.2

/-- The distinctions of a context of the one world. -/
abbrev Delta (g : Ctx) : (St g → Bool) → Prop :=
  fun f => (∃ d : APFPaper6.TiedGrid.Dn, f = gridSide g d) ∨ (∃ i, f = marksSide g i)

abbrev Dist (g : Ctx) : Type := {f : St g → Bool // Delta g f}

end APFOne
