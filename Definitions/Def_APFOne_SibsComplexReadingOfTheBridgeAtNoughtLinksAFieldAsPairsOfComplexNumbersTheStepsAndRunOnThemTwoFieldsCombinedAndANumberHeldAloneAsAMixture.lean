/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_SibsComplexReadingOfTheBridgeAtNoughtLinksAFieldAsPairsOfComplexNumbersTheStepsAndRunOnThemTwoFieldsCombinedAndANumberHeldAloneAsAMixture
title: Sib's complex reading of the bridge at nought links, in tree form: a field read as two complex numbers at each
 place; row 486's steps and their run on such fields; two fields combined with complex coefficients; and a number not
 nought held alone, as a mixture of one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 08:47 Pacific: "Yes, proceed", to carrying Sib's MSG 236
 statements 1, 3 and 4 into the tree on row 488. A direction; not a ruling. Sib's check file
 Derive1328/SameAtNoughtLinks.lean (dab36beb…23f9, in her package sib_item_3_inside_the_39_at_nought_links_check,
 db0b7f82…), built at this seat with her results. Her five definitions Z, cstep, crun, lin and pure0 are carried here
 word for word, in this seat's namespace, save that lin's two bound coefficient names are written c1 and c2, as
 the gate asks.
status: SUPPLIED definitions, Sib's typing choices. Z is the two-part reading cpart of row 486 at each place; cstep and
 crun are row 486's steps written on it; lin is arithmetic; pure0 is the one-number mixture of row 486's Mix.
statement: definitions only, and no claim: Z, cstep, crun, lin, pure0.
note: Beside the chain. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheBridgeAtNoughtLinksOnTheOneWorldItsStepsTheTickTheCommonKnockAndTheOccupantsKnockAtAPointItsMeasurementsEffectsMixturesReadingsAndMatrices

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open Complex (I)
open APFOne.BridgeAtNought (Step run cpart reading)

namespace APFOne.SibsSameAtNoughtLinks

/-- A field read as two complex numbers at each place. -/
def Z (ψ : V3 → Num4) : V3 → ℂ × ℂ := fun p => (cpart true (ψ p), cpart false (ψ p))

/-- The steps of row 486 read on the two complex numbers. -/
def cstep : Step → (V3 → ℂ × ℂ) → V3 → ℂ × ℂ
  | .tick k, F => fun p => ((F (behind k p)).1 + I * (F (behind k p)).2, (F (ahead k p)).1 - I * (F (ahead k p)).2)
  | .knock, F => fun p => (I * (F p).1, I * (F p).2)
  | .knockAt q, F => fun p => if p.x = q.x ∧ p.y = q.y ∧ p.z = q.z then (I * (F p).1, I * (F p).2) else F p

/-- The run on the two complex numbers. -/
def crun : List Step → (V3 → ℂ × ℂ) → V3 → ℂ × ℂ
  | [], F => F
  | s :: l, F => crun l (cstep s F)

/-- Two fields of pairs combined with complex coefficients. -/
def lin (c1 c2 : ℂ) (F G : V3 → ℂ × ℂ) : V3 → ℂ × ℂ := fun p =>
  (c1 * (F p).1 + c2 * (G p).1, c1 * (F p).2 + c2 * (G p).2)

/-- A number not nought, held alone, as a state of row 486's bridge. -/
def pure0 (v : Num4) (hv : weight v ≠ 0) : APFOne.BridgeAtNought.Mix :=
  ⟨1, ⟨fun _ => ((1 : ℚ), v), ⟨fun _ => ⟨by norm_num, hv⟩, by simp⟩⟩⟩

end APFOne.SibsSameAtNoughtLinks
