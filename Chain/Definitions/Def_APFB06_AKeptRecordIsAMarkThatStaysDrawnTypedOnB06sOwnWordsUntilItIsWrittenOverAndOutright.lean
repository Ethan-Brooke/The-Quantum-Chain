/-
APF Foundation Ledger, research row (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; not gated, not reviewed)
name: APFB06_AKeptRecordIsAMarkThatStaysDrawnTypedOnB06sOwnWordsUntilItIsWrittenOverAndOutright
title: A kept record is a mark that stays drawn, typed on the words of B06
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21 20:49 Pacific: "That last sentence of b06 can be derived". FOUNDATION_INPUTS revision
 2026-12-21.1: the basement's "A kept record is a mark that stays drawn." (the author's yes of 2026-11-25 19:44), and
 B06's sentences 5, 8 and 10. The form of B06 in Def_APFB06_B06AtRevision20261221_1..., which is PROPOSED.
status: DEFINITIONS. A READING TYPED, NOT RULED. Only the author settles how "stays drawn" is read here.
statement: in words.
 1. StaysUntilWrittenOver: once a process has kept a distinction's record, the distinction stays as it was through any
    process that writes on none of that record.
 2. DrawnWhereItEnds: the same sentence read outright. Where a process has kept a distinction's record, the distinction
    reads drawn where that process ends.
note: Read by stretches (record 125, call 33), a knock that turns a mark ends its record. Reading 1 adds that such a knock
 writes on the record. Record 114 says so and charges it, but it cites the ruling of 17 November that B06's last sentence
 was drawn from, so it is not used here. Reading 2 leaves no room for that charged knock.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB06_B06AtRevision20261221_1OneClauseForEachSentenceTheLastSaidOfDistinctionsWhoseRecordAnEarlierProcessKept

set_option autoImplicit false

namespace APFB06.SentenceBySentence
open APFPaper1.Continuation APFPaper1.Source APFPaper5.K1

section Form
variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
variable [∀ g, DecidableEq (Record g)]
variable (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
variable (resource : (g : Context) → WordFrom Frag g → R g)
variable (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
variable (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
variable (protocols : (g : Context) → Set (WordFrom Frag g))
variable (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
  Task (Cont step resource calibration C g) (D g) → Prop)
variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
  Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)

/-- "A kept record is a mark that stays drawn", read until it is written over: once a process has kept a distinction's
record, the distinction stays as it was through any process that writes on none of that record. -/
def StaysUntilWrittenOver : Prop :=
  ∀ (g : Context) (V W : Word Frag g g) (x₀ x y : Raw g), Executes step V x₀ x → Executes step W x y →
    ∀ t : Task (Cont step resource calibration C g) (D g),
      RecordKept (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g)
        (↑(keptByFragments keptFrag g V)) t →
      (∀ a ∈ itsRecord (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) t,
        a ∉ keptByFragments keptFrag g W) →
      t.1 (APFB01.physicalClass (Cont step resource calibration C g) y) =
        t.1 (APFB01.physicalClass (Cont step resource calibration C g) x)

/-- The same sentence read outright: where a process has kept a distinction's record, the distinction reads drawn where
that process ends. -/
def DrawnWhereItEnds : Prop :=
  ∀ (g : Context) (V : Word Frag g g) (x₀ x : Raw g), Executes step V x₀ x →
    ∀ t : Task (Cont step resource calibration C g) (D g),
      RecordKept (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g)
        (↑(keptByFragments keptFrag g V)) t →
      t.1 (APFB01.physicalClass (Cont step resource calibration C g) x) = true

end Form
end APFB06.SentenceBySentence
