/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFB06_SentenceElevenReadNarrowOffTheHistory
title: Sentence 11 of B06 read narrow off the history: a process that keeps no record changes no distinction whose record an earlier word kept; and the two proposed forms of B06 with it in place of the wide sentence
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. B06's sentence 11 as installed: "A process that keeps no record changes nothing that is
 recorded." R3 of 2026-11-28: what is recorded is the distinctions whose record is kept. The author, 2026-11-28 17:51
 Pacific, "I agree, proceed as advised" (call C: read narrow off the history, no list). The audit report of 2026-11-28,
 Task C, and this seat's CORRECTION of 17:40 on call 55. The two proposed forms copied here are those of
 Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes and Def_APF_B06_DeclaredInput_r2_proposed_on_words, whose
 first conjuncts are taken over byte for byte.
status: SUPPLIED. Names only. Nothing is derived here. "The records kept record a distinction" is typed from data
 already in the forms: some protocol finds, among the records kept, a set sufficient for the distinction's task. That
 reading of "whose record is kept" is this seat's. Said of words that begin and end in one context, as the wide form
 is.
statement: in words.
 1. RecordedBy: the records S record the task t when, for some protocol, some subset of S is sufficient for t.
 2. SentenceElevenWide: the wide sentence as the two proposed forms state it: a closed word that keeps no record
    leaves every distinction of the domain reading as it did.
 3. SentenceElevenNarrow: for every closed word before it and every closed word after it that keeps no record, every
    task that the earlier word's kept records record reads after the later word as it read before it.
 4. AmendedB06_proposed_bill_on_processes_narrow: the proposed form with the bill said of processes, with
    SentenceElevenNarrow as its third conjunct in place of the wide sentence.
 5. AmendedB06_20261118_proposed_on_words_narrow: the pass-96 form, likewise.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed_bill_on_processes

set_option autoImplicit false
namespace APFB06
open APFPaper1.Continuation

/-- 1. What a set of kept records records. -/
def RecordedBy
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (g : Context) (S : Finset (Record g)) (t : Task (Cont step resource calibration C g) (D g)) : Prop :=
  ∃ (p : {p // p ∈ protocols g}) (S' : Set (Record g)), S' ⊆ (↑S : Set (Record g)) ∧ sufficient g p S' t

/-- 2. The wide sentence, as the two proposed forms state it. -/
def SentenceElevenWide
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g)) : Prop :=
  ∀ (g : Context) (W : Word Frag g g) (x y : Raw g),
    keptByFragments keptFrag g W = ∅ → Executes step W x y →
      ∀ f ∈ D g, f (APFB01.physicalClass (Cont step resource calibration C g) y) =
        f (APFB01.physicalClass (Cont step resource calibration C g) x)

/-- 3. The narrow sentence, read off the history. -/
def SentenceElevenNarrow
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop) : Prop :=
  ∀ (g : Context) (V0 W : Word Frag g g) (x0 x y : Raw g),
    Executes step V0 x0 x → keptByFragments keptFrag g W = ∅ → Executes step W x y →
      ∀ t : Task (Cont step resource calibration C g) (D g),
        RecordedBy step resource calibration C D protocols sufficient g (keptByFragments keptFrag g V0) t →
          t.1 (APFB01.physicalClass (Cont step resource calibration C g) y) =
            t.1 (APFB01.physicalClass (Cont step resource calibration C g) x)

/-- 4. The proposed form with the bill said of processes, sentence 11 narrow. -/
def AmendedB06_proposed_bill_on_processes_narrow
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
      Set {p // p ∈ protocols g})
    (actualJoint :
      Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
    (epsilon : Context → ℝ) : Prop :=
  (∃ o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g),
    o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
    originalCost (J o.1) (fun p : {p // p ∈ protocols o.1} => resource o.1 p.val)
      (calibration o.1) o.2.carried ≤ (C o.1 : ENNReal) ∧
    ∃ p : {p // p ∈ protocols o.1}, p ∈ J o.1 o.2.carried ∧
      (∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val) ∧
      APFPaper1.Source.DrawsExactly
        (fun q : {p // p ∈ protocols o.1} =>
          (↑(keptByFragments keptFrag o.1 q.val.2) : Set (Record o.1)))
        (sufficient o.1) (usesToRealize o.1) (tested o.1) p o.2.carried ∧
      APFPaper1.Source.EveryPartDrawnAlone
        (fun q : {p // p ∈ protocols o.1} =>
          (↑(keptByFragments keptFrag o.1 q.val.2) : Set (Record o.1)))
        (sufficient o.1) (usesToRealize o.1) (tested o.1) o.2.carried) ∧
  (∀ g : Context,
    APFPaper1.Source.OneRecordEach
      (fun q : {p // p ∈ protocols g} => (↑(keptByFragments keptFrag g q.val.2) : Set (Record g)))
      (sufficient g) (usesToRealize g) ∧
    APFPaper1.Source.EveryRecordIsDrawn
      (fun q : {p // p ∈ protocols g} => (↑(keptByFragments keptFrag g q.val.2) : Set (Record g)))
      (sufficient g) (usesToRealize g) (tested g) ∧
    0 < epsilon g ∧
    (∀ w : WordFrom Frag g,
      (calibration g (resource g w) : ℝ) =
        epsilon g * ((keptByFragments keptFrag g w.2).card : ℝ)) ∧
    ∃ q0 : {p // p ∈ protocols g},
      APFPaper1.Source.DrawsExactly
        (fun q : {p // p ∈ protocols g} =>
          (↑(keptByFragments keptFrag g q.val.2) : Set (Record g)))
        (sufficient g) (usesToRealize g) (tested g) q0 ∅) ∧
  SentenceElevenNarrow step resource calibration C D protocols keptFrag sufficient

/-- 5. The pass-96 form, sentence 11 narrow. -/
def AmendedB06_20261118_proposed_on_words_narrow
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
      Set {p // p ∈ protocols g})
    (actualJoint :
      Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop)
    (epsilon : Context → ℝ) : Prop :=
  AmendedB06_20261118_proposed (Cont step resource calibration C) D protocols J
      (fun g p => resource g p.val) calibration C actualJoint
      (fun g p => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      sufficient usesToRealize tested epsilon ∧
    FreeOnWords resource calibration keptFrag ∧
    SentenceElevenNarrow step resource calibration C D protocols keptFrag sufficient

end APFB06
