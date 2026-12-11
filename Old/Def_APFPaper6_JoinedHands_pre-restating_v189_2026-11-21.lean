/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_JoinedHands
title: The mirror of a four-part number in its last part, and a wave joined to a partner by a turn about the last axis
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_LongWaves3 (pass 65); Def_APFPaper6_TurnRule3 (pass 61). The author's "Proceed." of
 2026-11-19 15:10 HST.
status: SUPPLIED. Nothing here is derived from a declared input or from a ruling. The joining is a
 candidate, put in by this seat to test a lead; no ruling says a way's number turns in place.
statement: mirrorZ A is A with its last part reversed. joinPair c s A B takes a pair of numbers, one for a
 wave and one for a partner; multiplies the first by A and the second by B, as a cycle does to each; then
 gives each c times itself and s times the other turned by the unit of the last axis.
-/
import Definitions.Def_APFPaper6_LongWaves3

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- A four-part number with its last part reversed. -/
def mirrorZ (A : Num4) : Num4 := ⟨A.r, A.x, A.y, -A.z⟩

/-- A cycle on a wave (`A`) and on a partner (`B`), then the two joined by `c` and `s` with a turn about
the last axis. -/
def joinPair (c s : ℤ) (A B : Num4) (ψ : Num4 × Num4) : Num4 × Num4 :=
  (nadd (nscale c (qmul A ψ.1)) (nscale s (qmul (⟨0, 0, 0, 1⟩ : Num4) (qmul B ψ.2))),
    nadd (nscale c (qmul B ψ.2)) (nscale s (qmul (⟨0, 0, 0, 1⟩ : Num4) (qmul A ψ.1))))

end APFPaper6.TurnRule3
