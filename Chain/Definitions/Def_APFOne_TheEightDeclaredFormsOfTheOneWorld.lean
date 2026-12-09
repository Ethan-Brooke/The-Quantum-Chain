/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_TheEightDeclaredFormsOfTheOneWorld
title: The eight declared forms said of the one world: seven of them in every context, B05's floor at one context, the record of a distinction, the family cost, the occupant's state at every context, and the condition that a marks context's rows keep exactly their own places
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 19:37 Pacific time: "Ok proceed". A direction. No ruling. The forms
 are the declared forms as the tie world's EightHold states them (Def_APFPaper6_TiedGridEightForms).
status: SUPPLIED definitions. B05's floor is said here context by context, because in the world of marks in
 word form a row keeps the record of every place whose side it can change, and where one place's mark reads
 another's cell that is more than the row's own places (Sib's register, row 6). `RowsKeepTheirOwn` names the
 condition under which it is not. The occupant's state at a context is the tied pair and every place of
 the marks marked. No declared input is consumed here.
statement: wholeRes; recOfD; fam; fcost; occAt; RowsKeepTheirOwn; SevenHold; MarginalFloorAt.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheSourceDataOfTheOneWorld
import Definitions.Def_APF_B01_DeclaredInput
import Definitions.Def_APF_B02_DeclaredInput
import Definitions.Def_APF_B03_DeclaredInput_r2
import Definitions.Def_APF_B04_DeclaredInput
import Definitions.Def_APF_B05_DeclaredInput_r2
import Definitions.Def_APF_B07a_DeclaredInput
import Definitions.Def_APF_B07b_DeclaredInput

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

/-- A protocol's whole resource: the records it keeps. -/
noncomputable def wholeRes (g : Ctx) (p : {p : WordFrom Fr g // p ∈ protocols g}) : Res g :=
  resource g p.val

open Classical in
/-- The record of a distinction: its grid reading's record, or its place's. -/
noncomputable def recOfD (g : Ctx) (D : Dist g) : Rec g :=
  if h : ∃ d : APFPaper6.TiedGrid.Dn, D.val = gridSide g d then
    Sum.inl (APFPaper6.TiedGrid.recOfDn g.1 (Classical.choose h))
  else Sum.inr (Classical.choose (D.property.resolve_left h))

/-- The records a distinction needs. -/
noncomputable def fam (g : Ctx) (D : Dist g) : Finset (Rec g) := {recOfD g D}

/-- The family cost of the ledger on the one world, in a context. -/
noncomputable abbrev fcost (g : Ctx) (S : Finset (Dist g)) : ℝ :=
  APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g) (uses g) S

/-- The occupant's state at a context: a pair tied at `p0`, and every place of the marks marked. -/
noncomputable def occAt (p0 : V3) (g : Ctx) : St g :=
  (APFPaper6.TiedGrid.occ p0, APFMark.Inside.stateOf g.2 Finset.univ)

/-- A marks context's rows keep exactly their own places. -/
def RowsKeepTheirOwn (b : MCtx) : Prop :=
  ∀ H : Finset (Fin (b.dims.1 + 1)),
    keptByFragments (Rec := fun g => Fin (g.dims.1 + 1)) APFMark.Words.keptFrag b
      (APFMark.Words.pOf b (APFMark.Inside.marksAt b H)).val.2 = H

/-- Seven of the eight declared forms, in every context: B01, B02, B03, B04, B06, B07a, B07b. -/
def SevenHold (C : NNReal) (hr : Respects C) (p0 : V3) : Prop :=
  (∀ g : Ctx, APF_B01_DeclaredInput (InClass C g)
      (fun (f : APFB01.PhysicalState (InClass C g) → Prop) (x : St g) =>
        f (APFB01.physicalClass (InClass C g) x))
      (fun (f : APFB01.PhysicalState (InClass C g) → Prop) (x : St g) =>
        f (APFB01.physicalClass (InClass C g) x))
      (fun (f : APFB01.PhysicalState (InClass C g) → Prop) (x : St g) =>
        f (APFB01.physicalClass (InClass C g) x))
      (fun (f : APFB01.PhysicalState (InClass C g) → Prop) (x : St g) =>
        f (APFB01.physicalClass (InClass C g) x))) ∧
    APFB02.B02SourceMeaning (Context := Ctx) (X := St) (Q := fun g => WordFrom Fr g)
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (Record := Rec)
      (InClass C) Delta maint suff uses ∧
    APFB03.B03TaskCost (Context := Ctx) (D := fun g => {f : St g → Bool // Delta g f})
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (R := Res)
      (Record := Rec) wholeRes calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Ctx) (fun g => ((cap C g : NNReal) : ℝ)) ∧
    APFB06.AmendedB06_20260914 (InClass C)
      (fun g => APFB06.physicalDomain (InClass C g) (Delta g) (hr g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (InClass C g) (Delta g) (hr g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (InClass C g) (Delta g) (hr g) t) s))
      wholeRes calibration (cap C) (actualJoint C hr p0) ∧
    APFB07a.A2Selection (Interface := Ctx)
      (Configuration := fun g => APFB01.PhysicalState (InClass C g))
      (fun g s => s = APFB01.physicalClass (InClass C g) (occAt p0 g)) (fun _ _ => (1 : ℝ))
      (fun g => APFB01.physicalClass (InClass C g) (occAt p0 g)) ∧
    APFB07b.BWUniqueMinimum (Interface := Ctx)
      (Configuration := fun g => APFB01.PhysicalState (InClass C g))
      (fun g s => s = APFB01.physicalClass (InClass C g) (occAt p0 g)) (fun _ _ => (1 : ℝ))

/-- B05's floor at one context, with every distinction tested and epsilon one. -/
def MarginalFloorAt (C : NNReal) (g : Ctx) : Prop :=
  (0 : ℝ) < 1 ∧ ∀ (S : Finset (Dist g)) (D : Dist g),
    APFPaper1.Source.familyAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
        ((cap C g : NNReal) : ℝ) S →
      APFPaper1.Source.familyAdmissible (wholeRes g) (calibration g) (maint g) (suff g) (uses g)
        ((cap C g : NNReal) : ℝ) (insert D S) →
      APFPaper1.Source.supportNovel (wholeRes g) (calibration g) (maint g) (suff g) (uses g) S D →
      (1 : ℝ) ≤ fcost g (insert D S) - fcost g S

end APFOne
