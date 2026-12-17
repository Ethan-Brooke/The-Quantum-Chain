/-
APF Foundation Ledger — definition node (Sib, 2026-12-16; research, record 196)
name: APFSib_TwoInputsOfTheFlatReceiversLawOneRoundOfTheGridThroughTheTubeFormsLinksAndThroughNoLinksAndTheReferenceAndTestedPlaces
title: Two inputs of the flat receiver's law; one round of the grid through the tube form's links and through no links;
 the reference and tested places
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 21:22 Pacific: "yes", to typing the exact pair found by this seat's script of
 21:20 (one round through the tube form's links breaks the flat receiver's conjugation law, and two lawful inputs come
 out with a reference entry alike and a tested entry turned by a quarter). Seeker 225 (Closet 4b1744e): on the flat
 receiver, no two runs keep a nonzero reference and turn another entry by i, by pass 215's law. The tube form is the
 world of record's links by the author's word of 27 November 13:31.
status: SUPPLIED definitions. Two fields, two rounds, two places and a law; nothing is chosen beyond them.
statement: definitions only, and no claim.
 1. flatTag p: (-i) raised to x + y + z, read modulo four; Seeker 215's position tag written as a power.
 2. ObeysFlatLaw C ψ: at every place the first part's conjugate is C times the tag times it, and the second part's is
    minus that times it; pass 215's row law for one way.
 3. inputA: a unit at (-2, 0, -2). inputB: i at (-2, -2, -2), minus one at (-2, -2, 0), i at (-2, 0, 0).
 4. tubeRound: the ticks along axes 1, 2 and 0, in that order, each through the tube form's links.
 5. flatRound: the same ticks on the grid's own tick, with no links.
 6. refPlace (-1, -1, -1) and testPlace (-1, -1, -3).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace
import Definitions.Def_APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt

set_option autoImplicit false

open APFPaper6.TurnRule3
open scoped ComplexConjugate

namespace APFSib.TubeQuarter

/-- 1. Seeker 215's position tag, written as a power of minus i. -/
noncomputable def flatTag (p : V3) : ℂ := (-Complex.I) ^ ((p.x + p.y + p.z) % 4).toNat

/-- 2. The flat receiver's law for one way, with constant `C`. -/
def ObeysFlatLaw (C : ℂ) (ψ : V3 → Num4) : Prop :=
  ∀ p : V3, conj (APFSib.Place.cpart (ψ p) 0) = C * flatTag p * APFSib.Place.cpart (ψ p) 0 ∧
    conj (APFSib.Place.cpart (ψ p) 1) = -(C * flatTag p) * APFSib.Place.cpart (ψ p) 1

/-- 3. The first input: a unit at (-2, 0, -2). -/
def inputA : V3 → Num4 := fun p => if p = ⟨-2, 0, -2⟩ then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩

/-- 3. The second input: i at (-2, -2, -2), minus one at (-2, -2, 0), i at (-2, 0, 0). -/
def inputB : V3 → Num4 := fun p =>
  if p = ⟨-2, -2, -2⟩ then ⟨0, 1, 0, 0⟩ else
  if p = ⟨-2, -2, 0⟩ then ⟨-1, 0, 0, 0⟩ else
  if p = ⟨-2, 0, 0⟩ then ⟨0, 1, 0, 0⟩ else ⟨0, 0, 0, 0⟩

/-- 4. One round through the tube form's links: axes 1, 2 and 0, in that order. -/
def tubeRound (ψ : V3 → Num4) : V3 → Num4 :=
  APFSib.Links.tickThrough 0 (APFOne.TubeForm.tubeFormLinks 0)
    (APFSib.Links.tickThrough 2 (APFOne.TubeForm.tubeFormLinks 2)
      (APFSib.Links.tickThrough 1 (APFOne.TubeForm.tubeFormLinks 1) ψ))

/-- 5. The same round on the grid's own tick, with no links. -/
def flatRound (ψ : V3 → Num4) : V3 → Num4 :=
  APFPaper6.MarkGrid.tickField 0 (APFPaper6.MarkGrid.tickField 2 (APFPaper6.MarkGrid.tickField 1 ψ))

/-- 6. The reference place. -/
def refPlace : V3 := ⟨-1, -1, -1⟩

/-- 6. The tested place. -/
def testPlace : V3 := ⟨-1, -1, -3⟩

end APFSib.TubeQuarter
