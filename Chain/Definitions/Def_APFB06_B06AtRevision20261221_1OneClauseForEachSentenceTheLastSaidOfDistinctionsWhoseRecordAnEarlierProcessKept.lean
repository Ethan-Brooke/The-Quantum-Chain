/-
APF Foundation Ledger, research row (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; not gated, not reviewed)
name: APFB06_B06AtRevision20261221_1OneClauseForEachSentenceTheLastSaidOfDistinctionsWhoseRecordAnEarlierProcessKept
title: B06 at revision 2026-12-21.1, one clause for each sentence
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21 16:02 Pacific: "Yes", to "Shall I take B06's form next?". FOUNDATION_INPUTS revision
 2026-12-21.1, B06 current_wording, its terms, and its amendment_20261120. The author's calls 13 to 22 of 2026-11-27;
 R3 and call C of 2026-11-28; the second audit report of 2026-11-28, Task C; record 234. Rows of the reduced B06.
status: DEFINITIONS. PROPOSED, NOT CERTIFIED. Only the author certifies a form of an input.
statement: in words. The wording is quoted from the installed file; "installed" numbers follow it as it now reads.
 1 to 4. "The world is instantiated: distinctions are actually drawn, including irreducibly joint distinctions. For at
    least one actually instantiated irreducibly joint structural alignment o in its original context Gamma, let S be its
    entire nonempty carried family. In addition to the original held-family bound kappa_Gamma(S) <= C_Gamma, there exist
    a whole protocol p in the unchanged original joint class J_Gamma(S) and an original raw input x such that the same
    complete p belongs to Cont_Gamma(x). The original full task conditions, support, whole-resource accounting,
    calibration and context budget are retained.": Sentences1To4.
 5. "To draw a distinction is to keep its record: each distinction has one record, the same in every protocol, and a
    protocol draws the distinction exactly when it keeps that record.": Sentence5 (call 14).
 6. "Every record a protocol keeps is the record of some tested distinction or family of tested distinctions, and is used
    for it.": Sentence6 (call 15 for "used for it"; call 16 for "tested").
 7. "Every process pays epsilon for each record it keeps, and nothing else, where epsilon is positive and fixed by the
    context.": Sentence7 (calls 17, 18, 19).
 8. "In every context some protocol draws no distinction.": Sentence8.
 9. "The occupant draws exactly its family, and every part of that family is drawn alone by some protocol.": Sentence9,
    said of the o and p of sentences 1 to 4 (call 22).
 10. "A process that keeps no record changes nothing that is recorded.": Sentence10. By R3 what is recorded is the
    distinctions whose record is kept; by call C it is read off what an earlier process kept. "Its record" is taken in
    sentence 5's sense: the records every protocol that draws the distinction keeps.
 B06 is all ten together. "A process that keeps no record costs nothing." is not a clause: it is derived (record 234).
note: What stays supplied, as in the form certified on 27 November: which alignments are irreducibly joint
 (`actualJoint`). The ruled reading (call 23, JointByTheTie) is typed on file and is not joined to this form. Also
 supplied: the joint class, sufficiency, use, the tested predicate and epsilon (calls 15, 16, 21).
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB06_SentenceElevenReadNarrowOffTheHistory

set_option autoImplicit false

namespace APFB06.SentenceBySentence
open APFPaper1.Continuation APFPaper1.Source APFPaper5.K1

section Reading
variable {D P Record : Type*}
variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
  (usesToRealize : P → D → Set Record → Prop)

/-- A protocol draws a distinction: it keeps a set of records sufficient for it, and uses it. -/
def Draws (p : P) (d : D) : Prop :=
  ∃ sigma : Set Record, sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma

/-- Its record: the records that every protocol drawing the distinction keeps. -/
def itsRecord (d : D) : Set Record :=
  {a | ∀ p : P, Draws maintained sufficient usesToRealize p d → a ∈ maintained p}

/-- The kept records `S` hold the record of `d`: some protocol draws `d`, and its record is among `S`. -/
def RecordKept (S : Set Record) (d : D) : Prop :=
  (∃ p : P, Draws maintained sufficient usesToRealize p d) ∧
    itsRecord maintained sufficient usesToRealize d ⊆ S

end Reading

section Form
variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
variable [∀ g, DecidableEq (Record g)]
variable (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
variable (resource : (g : Context) → WordFrom Frag g → R g)
variable (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
variable (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
variable (protocols : (g : Context) → Set (WordFrom Frag g))
variable (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
  Set {p // p ∈ protocols g})
variable (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
variable (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
  Task (Cont step resource calibration C g) (D g) → Prop)
variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
  Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
variable (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
variable (epsilon : Context → ℝ)

/-- What a protocol of `g` keeps: what its fragments keep. -/
abbrev keptByProtocol (g : Context) (p : {p // p ∈ protocols g}) : Set (Record g) :=
  ↑(keptByFragments keptFrag g p.val.2)

/-- Sentences 1 to 4: an actually instantiated joint alignment `o`, its entire nonempty carried family inside the
context's capacity, and a whole protocol `p` of the original joint class that can follow some raw input. -/
def Sentences1To4 (o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g))
    (p : {p // p ∈ protocols o.1}) : Prop :=
  o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
    originalCost (J o.1) (fun q : {p // p ∈ protocols o.1} => resource o.1 q.val) (calibration o.1)
      o.2.carried ≤ (C o.1 : ENNReal) ∧
    p ∈ J o.1 o.2.carried ∧ ∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val

/-- Sentence 5: each distinction has one record, the same in every protocol, and a protocol draws it exactly when it
keeps that record. -/
def Sentence5 : Prop :=
  ∀ g : Context, OneRecordEach (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g)

/-- Sentence 6: every record a protocol keeps is the record of some tested family it draws. -/
def Sentence6 : Prop :=
  ∀ g : Context, EveryRecordIsDrawn (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) (tested g)

/-- Sentence 7: every process pays epsilon for each record it keeps, and nothing else; epsilon is positive and fixed
by the context. -/
def Sentence7 : Prop :=
  ∀ g : Context, 0 < epsilon g ∧ ∀ w : WordFrom Frag g,
    (calibration g (resource g w) : ℝ) = epsilon g * ((keptByFragments keptFrag g w.2).card : ℝ)

/-- Sentence 8: in every context some protocol draws no distinction. -/
def Sentence8 : Prop :=
  ∀ g : Context, ∃ q₀ : {p // p ∈ protocols g},
    DrawsExactly (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) (tested g) q₀ ∅

/-- Sentence 9: the occupant draws exactly its family, and every part of that family is drawn alone. -/
def Sentence9 (o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g))
    (p : {p // p ∈ protocols o.1}) : Prop :=
  DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) p o.2.carried ∧
    EveryPartDrawnAlone (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1)
      o.2.carried

/-- The shape of the last sentence, for a given sense `recorded` of "is recorded by these kept records": a process that
keeps no record leaves as it was every distinction that an earlier process recorded. -/
def LeavesTheRecorded
    (recorded : (g : Context) → Finset (Record g) → Task (Cont step resource calibration C g) (D g) → Prop) : Prop :=
  ∀ (g : Context) (V W : Word Frag g g) (x₀ x y : Raw g),
    Executes step V x₀ x → keptByFragments keptFrag g W = ∅ → Executes step W x y →
      ∀ t : Task (Cont step resource calibration C g) (D g), recorded g (keptByFragments keptFrag g V) t →
        t.1 (APFB01.physicalClass (Cont step resource calibration C g) y) =
          t.1 (APFB01.physicalClass (Cont step resource calibration C g) x)

/-- Sentence 10: a process that keeps no record changes nothing that is recorded. A distinction is recorded when its
record, in sentence 5's sense, is among the records an earlier process kept. -/
def Sentence10 : Prop :=
  LeavesTheRecorded step resource calibration C D keptFrag fun g S t =>
    RecordKept (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) (↑S) t

/-- Every sentence of B06 but the last. -/
def Sentences1To9 : Prop :=
  (∃ o p, Sentences1To4 step resource calibration C D protocols J actualJoint o p ∧
      Sentence9 step resource calibration C D protocols keptFrag sufficient usesToRealize tested o p) ∧
    Sentence5 step resource calibration C D protocols keptFrag sufficient usesToRealize ∧
    Sentence6 step resource calibration C D protocols keptFrag sufficient usesToRealize tested ∧
    Sentence7 resource calibration keptFrag epsilon ∧
    Sentence8 step resource calibration C D protocols keptFrag sufficient usesToRealize tested

/-- B06, whole, at revision 2026-12-21.1. -/
def B06 : Prop :=
  Sentences1To9 step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested
      epsilon ∧
    Sentence10 step resource calibration C D protocols keptFrag sufficient usesToRealize

end Form
end APFB06.SentenceBySentence
