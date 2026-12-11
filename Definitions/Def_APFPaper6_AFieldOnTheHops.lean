/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_AFieldOnTheHops
title: Data for the grid with three directions: one record of a rule with a number on every hop, each number at a place multiplied from the far side by the number of the hop it arrives by; the rewriting of the numbers at every place by a number of the place's own; and the hop numbers that make up for that rewriting
inputs_revision: 2026-11-20.2 (no declared input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_OneAxisRule (pass 74) and Def_APFPaper6_ThereAndBack (pass 75), whose records this
 follows hop for hop; Def_APFPaper6_PlaceAsCarrier (pass 81), whose product from the far side at a
 place (h6rmul) is used. The author, 2026-11-20 15:44 HST: "Yes", to this seat's question "Shall I
 put a field on the hops next and test whether anything can act on one hand?" The other seat's
 INVESTIGATION_quantum_and_gauge_consequences_of_a_charge_on_carrying_2026-11-16, as a search of the
 project returned it: numbers on the connections; how alternatives are compared from place to place
 is convention; what is carried round a loop is a fact.
standing: SUPPLIED. Bare data. It meets no declared form. No earlier definition is changed or removed.
 That a field is a number on every hop, taken from the far side, is this seat's choice and is not
 ruled.
statement: fieldStepG tab g ψ is one record on the pattern ψ with the table tab and the field g: the
 number at the place x with a heading is the table's number for that heading at the place one hop
 back, times, from the far side, the number g gives to the hop from that place along that heading.
 With tab the table onto the next axis, the table onto the axis before, or no table, and with the
 plain number one on every hop, it is the record of the rule now on file (the theorem file types
 this). rewriteAt u ψ is the pattern ψ with the numbers at each place x multiplied from the far side
 by u x. rewriteHops u g gives the hop from x along h the number: the mirror of u x, times g x h,
 times u at the place the hop arrives at.
-/
import Definitions.Def_APFPaper6_PlaceAsCarrier

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- One record with the table `tab` and a number on every hop. -/
def fieldStepG (tab : Headings6 → Headings6) (g : V3 → Heading → Num4) (ψ : V3 → Headings6)
    (x : V3) : Headings6 :=
  ⟨qmul (tab (ψ ⟨x.x - 1, x.y, x.z⟩)).px (g ⟨x.x - 1, x.y, x.z⟩ .px),
    qmul (tab (ψ ⟨x.x + 1, x.y, x.z⟩)).mx (g ⟨x.x + 1, x.y, x.z⟩ .mx),
    qmul (tab (ψ ⟨x.x, x.y - 1, x.z⟩)).py (g ⟨x.x, x.y - 1, x.z⟩ .py),
    qmul (tab (ψ ⟨x.x, x.y + 1, x.z⟩)).my (g ⟨x.x, x.y + 1, x.z⟩ .my),
    qmul (tab (ψ ⟨x.x, x.y, x.z - 1⟩)).pz (g ⟨x.x, x.y, x.z - 1⟩ .pz),
    qmul (tab (ψ ⟨x.x, x.y, x.z + 1⟩)).mz (g ⟨x.x, x.y, x.z + 1⟩ .mz)⟩

/-- The numbers at every place multiplied from the far side by a number of the place's own. -/
def rewriteAt (u : V3 → Num4) (ψ : V3 → Headings6) (x : V3) : Headings6 := h6rmul (ψ x) (u x)

/-- The hop numbers that make up for that rewriting. -/
def rewriteHops (u : V3 → Num4) (g : V3 → Heading → Num4) (x : V3) (h : Heading) : Num4 :=
  qmul (qmul (qconj (u x)) (g x h)) (u (stepTo3 x h))

end APFPaper6.TurnRule3
