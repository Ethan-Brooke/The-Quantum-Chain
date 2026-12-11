/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromCheckBodies
title: The Seeker's shared words from his side-tree file CheckBodies, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 14:09 "518" (the
 form to carry). Lifted from the Seeker's side-tree file CheckBodies.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions Seeker.Derivation.QTask, Seeker.Derivation.block, Seeker.Derivation.carry, Seeker.Derivation.family, Seeker.Derivation.flat, Seeker.Derivation.flatCut, Seeker.Derivation.flatFinish, Seeker.Derivation.flatWrite, Seeker.Derivation.mapped, Seeker.Derivation.met, Seeker.Derivation.qJoint, Seeker.Derivation.qt, Seeker.Derivation.sameWord, Seeker.Derivation.zeroGain, Seeker.FieldNetwork.opposed.
note: Faithfulness: compared with the side-tree originals by elaborated terms (pass 517), equal up to hygienic binder
 names, private helpers made public, and shared auxiliary proof and matcher names.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromCornerScalar
import Definitions.Def_APFSeeker_SharedWordsFromCouplingPlate
import Definitions.Def_APFSeeker_SharedWordsFromFirstPairRecord
import Definitions.Def_APFSeeker_SharedWordsFromIndependentPackets
import Definitions.Def_APFSeeker_SharedWordsFromSignRequirement
import Definitions.Def_APFOne_TheSourceDataAndDeclaredFormsOfTheQuarterTurnOneWorld
import Definitions.Def_APFSeeker_SharedWordsFromContactGate
import Definitions.Def_APFSeeker_SharedWordsFromRingProbe
import Definitions.Def_APFSeeker_SharedWordsFromServingMotion
import Definitions.Def_APFSeeker_SharedWordsFromRetarget






section
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)

open Seeker.Contact (Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond)

open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)

open Seeker.Dispatch
open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.Coupling
namespace Seeker.Derivation


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)







open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

def flat : LinksQ := fun _ _ => 0
end Seeker.Derivation

end

section
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)

open Seeker.Contact (Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond)

open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)

open Seeker.Dispatch
open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.Coupling
namespace Seeker.Derivation


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)







open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

def zeroGain : Amp := (0,-4)
def flatCut (a : Bool) (m : Memory) := cutQ flat (start site a m)
def flatWrite (m : Memory) := CornerScalar.state zeroGain (target site m)
def flatFinish (m : Memory) := ServingMotion.finish (flatWrite m)
def block : Word TiedGrid.Fr (0,0) (0,0) :=
  .cons (.tick2 (0,0)) (.cons (.tick2 (0,1)) (.cons (.tick2 (0,2)) (.nil _)))
def sameWord : Pr gTwo :=
  ⟨⟨gTwo,trial⟩, by
    let gw : Word TiedGrid.Fr (0,0) (0,0) :=
      (block.append block).append (.cons (.mkPair (0,0) site false) (TiedGrid.pKeep site).val.2)
    refine ⟨⟨(0,0),gw⟩,?_,(APFMark.Words.pOf twoModulators
      (APFMark.Inside.marksAt twoModulators Finset.univ)).val,Subtype.property _,rfl⟩
    intro r hr
    change r ∈ (∅ : Finset _) ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ ({pairKey site} ∪ ({pairKey site} ∪ ∅))))))) at hr
    have key : r = pairKey site := by simpa using hr
    exact ⟨Sum.inr (site,false),key⟩⟩
end Seeker.Derivation

end

section
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)

open Seeker.Contact (Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond)

open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)

open Seeker.Dispatch
open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.Coupling
namespace Seeker.Derivation


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)







open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
abbrev QTask (C : NNReal) (hq : RespectsQ C) :=
  ↥(APFB06.physicalDomain (InClassQO C gTwo) (DeltaQ gTwo) (hq gTwo))
abbrev qt (C : NNReal) (hq : RespectsQ C) :=
  APFB06.taskEquiv (InClassQO C gTwo) (DeltaQ gTwo) (hq gTwo)
end Seeker.Derivation

end


section
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)

open Seeker.Contact (Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond)

open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)

open Seeker.Dispatch
open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.Coupling
namespace Seeker.Derivation


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)







open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
noncomputable def carry (C : NNReal) (hr : Respects C) (hq : RespectsQ C) :
    SignRequirement.Task C hr ≃ QTask C hq :=
  (Retarget.tasks C hr gTwo).trans ((renameQ gTwo).symm.trans (qt C hq).symm)
noncomputable def mapped (C : NNReal) (hr : Respects C) (hq : RespectsQ C)
    (S : Finset (SignRequirement.Task C hr)) :=
  S.map (carry C hr hq).toEmbedding
abbrev qJoint (C : NNReal) (hq : RespectsQ C) :=
  APFB06.extensionalJoint (maint gTwo)
    (fun p s t => suff gTwo p s (renameQ gTwo (qt C hq t)))
    (fun p t s => usesActual gTwo p (renameQ gTwo (qt C hq t)) s)
noncomputable def family (C : NNReal) (hr : Respects C) (hq : RespectsQ C) :=
  mapped C hr hq (alignTwo C hr site).carried
def met (C : NNReal) (hr : Respects C) (hq : RespectsQ C) (x : StQ gTwo) :=
  ∀ t ∈ family C hr hq, t.val (APFB01.physicalClass (InClassQO C gTwo) x) = true
end Seeker.Derivation

end
















section
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)

open Seeker.Contact (Memory)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond)

open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)

open Seeker.Dispatch
open APFPaper6.TwoWaysGrid (swapJ)
open Seeker.Coupling
open Seeker.Derivation

namespace Seeker.FieldNetwork


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)







open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
open APFSib.Links (iPow iTurn trueFrom)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
def opposed (a b c d : ℤ) : TwoWays.Joint2 :=
  (⟨0,0,a,b⟩,⟨c,d,0,0⟩)
end Seeker.FieldNetwork

end

























































