/-
APF Foundation Ledger, research row (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; not gated, not reviewed)
name: APFB06_what_turns_a_recorded_distinction_writes_on_its_own_record_and_pays_at_least_epsilon_from_record_246_and_sentence_7
title: What turns a recorded distinction writes on its own record and pays at least epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: record 246: the author, 2026-12-21 20:59 Pacific, "Yes, that's precisely what it means", to "Does "stays drawn" mean
 that a kept mark stays as it is until its record is written over, so that nothing can end a record for free?".
 FOUNDATION_INPUTS revision 2026-12-21.1: the basement's "A kept record is a mark that stays drawn." and B06's sentence 7.
status: PROVED (standard axioms), of the typed forms, which are PROPOSED.
statement: in words. Let a process keep a distinction's record, and let a later process of the same context turn that
 distinction.
 1. The later process writes on that distinction's own record.
 2. So by sentence 7 it pays at least epsilon.
note: This is what the ruling of 17 November ("a record pins its side") and record 114 say of a turned recorded side. Here
 neither is used. Said of processes that begin and end in one context. Nothing is said of a side that is not recorded.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB06_AKeptRecordIsAMarkThatStaysDrawnTypedOnB06sOwnWordsUntilItIsWrittenOverAndOutright

set_option autoImplicit false

namespace APFB06.SentenceBySentence
open APFPaper1.Continuation APFPaper1.Source APFPaper5.K1

section WrittenOver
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
variable (epsilon : Context → ℝ)

/-- 1. What turns a distinction whose record was kept writes on that distinction's own record. -/
theorem what_turns_a_recorded_distinction_writes_on_its_own_record
    (h : StaysUntilWrittenOver step resource calibration C D protocols keptFrag sufficient usesToRealize)
    (g : Context) (V W : Word Frag g g) (x₀ x y : Raw g) (hx : Executes step V x₀ x) (hW : Executes step W x y)
    (t : Task (Cont step resource calibration C g) (D g))
    (ht : RecordKept (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g)
      (↑(keptByFragments keptFrag g V)) t)
    (turned : t.1 (APFB01.physicalClass (Cont step resource calibration C g) y) ≠
      t.1 (APFB01.physicalClass (Cont step resource calibration C g) x)) :
    ∃ a ∈ itsRecord (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) t,
      a ∈ keptByFragments keptFrag g W := by
  by_contra hno
  exact turned (h g V W x₀ x y hx hW t ht fun a ha hW' => hno ⟨a, ha, hW'⟩)

/-- 2. **And it is charged:** its bill is at least epsilon, by sentence 7. -/
theorem what_turns_a_recorded_distinction_pays_epsilon
    (h : StaysUntilWrittenOver step resource calibration C D protocols keptFrag sufficient usesToRealize)
    (h7 : Sentence7 resource calibration keptFrag epsilon)
    (g : Context) (V W : Word Frag g g) (x₀ x y : Raw g) (hx : Executes step V x₀ x) (hW : Executes step W x y)
    (t : Task (Cont step resource calibration C g) (D g))
    (ht : RecordKept (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g)
      (↑(keptByFragments keptFrag g V)) t)
    (turned : t.1 (APFB01.physicalClass (Cont step resource calibration C g) y) ≠
      t.1 (APFB01.physicalClass (Cont step resource calibration C g) x)) :
    epsilon g ≤ (calibration g (resource g ⟨g, W⟩) : ℝ) := by
  obtain ⟨a, -, ha⟩ := what_turns_a_recorded_distinction_writes_on_its_own_record step resource calibration C D
    protocols keptFrag sufficient usesToRealize h g V W x₀ x y hx hW t ht turned
  rw [(h7 g).2 ⟨g, W⟩]
  have hc : (1 : ℝ) ≤ ((keptByFragments keptFrag g W).card : ℝ) :=
    Nat.one_le_cast.2 (Finset.card_pos.2 ⟨a, ha⟩)
  exact le_mul_of_one_le_right (h7 g).1.le hc

end WrittenOver
end APFB06.SentenceBySentence
