/-
APF Foundation Ledger — definition node DRAFT, PROPOSED FORM ONLY (session EthanBrooke-01WrrBvu, 2026-11-20;
 not gated, not reviewed, not released, not a live node)
name: APF_B06_DeclaredInput_r2_proposed
title: A proposed declared form for the reduced B06 of proposed inputs revision 2026-11-18.1: its first nine sentences, on the data of the present declared form with the record data added
inputs_revision: 2026-11-18.3
proposed_for_inputs_revision: 2026-11-18.1, the pull-back seat's proposal (NOT INSTALLED; it has no
 permission line; it was drafted against revision 2026-11-17.4 and the live file is 2026-11-18.3)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's word of 2026-11-20 08:57 HST, "Reduced", to this seat's question
 "Which is it: B06 as it stands, or the reduced B06?" (this seat's record
 RULING_the_declared_forms_are_to_be_written_for_the_reduced_B06_2026-11-20). The pull-back seat's
 PROPOSED_FOUNDATION_INPUTS_rev_2026-11-18.1.json, read on the build machine (sha256
 24537b3bae58baa48ad711b59c59a2227a572f939640b78659d1dfe5d46fcd71): B06's proposed wording in full,
 and of amendment_20261118 the new sentences, terms, scope, formal reference, the open list and what
 is not asserted. Def_APF_B06_DeclaredInput (the present declared form), in full. The pull-back seat's
 Def_APFPaper1_DrawingIsKeeping, Def_APFPaper1_OneRecordEach and Def_APFPaper1_DrawsExactly, in this
 tree with their bytes unchanged since pass 87; they are named by that proposal as the typings and
 are imported, not copied.
status: PROPOSED, NOT A DECLARED FORM. Nothing rests on it. Its fidelity is not certified: the
 proposal itself says of the typings it names that every one is the pull-back seat's and is not ruled.
 It covers sentences 1 to 9 of the reduced B06. The two kept sentences on processes (10 and 11) are
 NOT in it: they need the foundation's word data, with what each fragment keeps added, and that is
 not designed here.
statement: AmendedB06_20261118_proposed is the present form of 2026-09-14 with five things added. In
 the one actual alignment that form names, the whole protocol it names draws exactly the alignment's
 entire carried family, and every part of that family is drawn alone by some protocol (sentence 9;
 "the occupant" is that protocol and "its family" that family, as the proposal's terms say). In every
 context: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record (sentence 5); every record a protocol keeps is the
 record of some tested distinction or family, and is used for it (sentence 6); epsilon is positive,
 every protocol keeps finitely many records and bills epsilon for each and nothing else (sentence 7);
 and some protocol draws no distinction (sentence 8).
choices made here, each open to the author: (a) sentence 5 is typed by OneRecordEach, the typing
 closest to its words, and not by KeepingDraws; (b) what a protocol keeps as a finite set is said to
 exist inside the form and is not a datum; (c) the tested guard and epsilon are data of this form, B05
 being retired as an input in that proposal; (d) sentence 7 is said of protocols, as the proposal
 words it, and not of processes.
-/
import Definitions.Def_APF_B06_DeclaredInput
import Definitions.Def_APFPaper1_DrawsExactly

set_option autoImplicit false
namespace APFB06

/-- The proposed form of the reduced B06, sentences 1 to 9. The first conjunct is the form of
2026-09-14 with sentence 9 said of the same alignment and the same whole protocol. The second is
sentences 5 to 8, in every context. -/
def AmendedB06_20261118_proposed
    {Context : Type*} {Raw FullProcess Resource Record : Context → Type*}
    (Cont : (g : Context) → Raw g → FullProcess g → Prop)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont g) → Bool))
    (protocols : (g : Context) → Set (FullProcess g))
    (J : (g : Context) → Finset (Task (Cont g) (D g)) → Set {p // p ∈ protocols g})
    (wholeResource : (g : Context) → {p // p ∈ protocols g} → Resource g)
    (calibration : (g : Context) → Resource g → NNReal)
    (C : Context → NNReal)
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont g) (D g)))
    (maintained : (g : Context) → {p // p ∈ protocols g} → Set (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} → Task (Cont g) (D g) →
      Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont g) (D g) → Prop)
    (epsilon : Context → ℝ) : Prop :=
  (∃ o : Sigma fun g => OriginalAlignment (Cont g) (D g),
    o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
    originalCost (J o.1) (wholeResource o.1) (calibration o.1) o.2.carried ≤
      (C o.1 : ENNReal) ∧
    ∃ p : {p // p ∈ protocols o.1}, p ∈ J o.1 o.2.carried ∧
      (∃ x : Raw o.1, Cont o.1 x p.val) ∧
      APFPaper1.Source.DrawsExactly (maintained o.1) (sufficient o.1) (usesToRealize o.1)
        (tested o.1) p o.2.carried ∧
      APFPaper1.Source.EveryPartDrawnAlone (maintained o.1) (sufficient o.1) (usesToRealize o.1)
        (tested o.1) o.2.carried) ∧
  ∀ g : Context,
    APFPaper1.Source.OneRecordEach (maintained g) (sufficient g) (usesToRealize g) ∧
    APFPaper1.Source.EveryRecordIsDrawn (maintained g) (sufficient g) (usesToRealize g)
      (tested g) ∧
    (0 < epsilon g ∧ ∃ kept : {p // p ∈ protocols g} → Finset (Record g),
      APFPaper1.Source.BillIsEpsilonPerRecord (wholeResource g) (calibration g) (maintained g)
        kept (epsilon g)) ∧
    ∃ q0 : {p // p ∈ protocols g},
      APFPaper1.Source.DrawsExactly (maintained g) (sufficient g) (usesToRealize g) (tested g)
        q0 ∅

end APFB06
