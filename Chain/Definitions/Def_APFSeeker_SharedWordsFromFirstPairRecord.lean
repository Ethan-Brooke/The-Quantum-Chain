/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromFirstPairRecord
title: The Seeker's shared words from his side-tree file FirstPairRecord, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 14:09 "518" (the
 form to carry). Lifted from the Seeker's side-tree file FirstPairRecord.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions APFOne.FirstPairRecord.fullProtocol, APFOne.FirstPairRecord.rawJoint, APFOne.FirstPairRecord.start, APFOne.FirstPairRecord.target.
note: Faithfulness: compared with the side-tree originals by elaborated terms (pass 517), equal up to hygienic binder
 names, private helpers made public, and shared auxiliary proof and matcher names.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromMissingMate
import Definitions.Def_APFSeeker_SharedWordsFromTurnWriter


set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside (twoModulators)
open APFOne.TurnWriter
namespace APFOne.FirstPairRecord

/-- A product of two independently specified one-way numbers. Reversing the
two discarded entries leaves the two retained entries fixed. -/
def rawJoint (flip : Bool) : TwoWays.Joint2 :=
  if flip then TwoWays.pairOf ⟨1,0,1,0⟩ ⟨-1,0,1,0⟩
  else TwoWays.pairOf ⟨1,0,-1,0⟩ ⟨1,0,1,0⟩
/-- The grid record book is empty and the only occupied cell holds the product.
The two spectator modulators can carry any original preparation. -/
def start (p : V3) (flip : Bool) (marks : APFMark.Words.St twoModulators) : St gTwo :=
  ((fun _ => false, onlyAtJ p p (rawJoint flip)), marks)
def target (p : V3) (marks : APFMark.Words.St twoModulators) : St gTwo :=
  (TiedGrid.occ p, marks)
/-- The complete writer-and-keeper word itself qualifies as an original
protocol. Both its first grid operation and its read keep the one named
grid record; the original marks suffix is unchanged. -/
def fullProtocol (p : V3) : Pr gTwo :=
  ⟨⟨gTwo, writeServe p⟩, by
    let gridWord : Word TiedGrid.Fr (0,0) (0,0) :=
      .cons (.mkPair (0,0) p false) (TiedGrid.pKeep p).val.2
    refine ⟨⟨(0,0),gridWord⟩,?_,(APFMark.Words.pOf twoModulators
      (APFMark.Inside.marksAt twoModulators Finset.univ)).val,Subtype.property _,rfl⟩
    intro r hr
    change r ∈ ({pairKey p} : Finset _) ∪ ({pairKey p} ∪ ∅) at hr
    have key : r = pairKey p := by simpa using hr
    exact ⟨Sum.inr (p,false),key⟩⟩
end APFOne.FirstPairRecord

