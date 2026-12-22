/-
APF Foundation Ledger, research row (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; not gated, not reviewed)
name: APFB06_B06_sentence_by_sentence_what_it_gives_how_it_stands_to_the_form_certified_on_27_November_and_when_the_readings_of_its_last_sentence_agree
title: What B06 gives, sentence by sentence, and how it stands to the forms on file
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21 16:02 Pacific: "Yes", to "Shall I take B06's form next?". FOUNDATION_INPUTS revision
 2026-12-21.1, B06 current_wording, its terms, and its amendment_20261120. The author's calls 13 to 22 of 2026-11-27;
 R3 and call C of 2026-11-28; the second audit report of 2026-11-28, Task C; record 234. Rows of the reduced B06.
status: PROVED (standard axioms), of the form in Def_APFB06_B06AtRevision20261221_1OneClauseForEachSentenceTheLastSaidOfDistinctionsWhoseRecordAnEarlierProcessKept, which is PROPOSED.
statement: in words.
 1. By sentence 5 a protocol draws a distinction exactly when it keeps its record, where its record is the records every
    protocol that draws it keeps.
 2. A protocol that draws exactly a family keeps exactly the records that family needs (Auditor 246, exactKept).
 3. A protocol that draws one distinction alone keeps exactly its record.
 4. On one protocol, each tested member of a family drawn exactly, with every part drawn alone, has a record the rest of
    the family does not need (Auditor 246, privateOnP).
 5. The form certified by the author on 27 November is this form with its last sentence read wide.
 6. The form of 28 November is this form with its last sentence read through sufficient sets.
 7. The certified form gives this one. 8. This one gives the form of 14 September.
 9. A process that keeps no record costs nothing, from sentence 7 alone.
 10. What an earlier protocol drew stays as it was through any process that keeps no record.
 11. The reading through sufficient sets gives the last sentence, where each distinction drawn at all is drawn by some
    protocol that keeps no more than its record.
 12. The last sentence gives the reading through sufficient sets, where a set is sufficient for a distinction only if the
    distinctions whose records it holds settle that distinction.
 13. The occupant's protocol keeps exactly the records its family needs, at epsilon each.
note: 11 and 12 carry their conditions as hypotheses. They are readings of "sufficient" and of which protocols there are,
 and are not derived here.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB06_B06AtRevision20261221_1OneClauseForEachSentenceTheLastSaidOfDistinctionsWhoseRecordAnEarlierProcessKept
import Definitions.Def_APFPaper1_NarrowFloorOnWords

set_option autoImplicit false

namespace APFB06.SentenceBySentence
open APFPaper1.Continuation APFPaper1.Source APFPaper5.K1

section Reading
variable {D P Record : Type*} {maintained : P → Set Record} {sufficient : P → Set Record → D → Prop}
  {usesToRealize : P → D → Set Record → Prop} {tested : D → Prop}

theorem serves_one_iff (p : P) (d : D) :
    SourceServes maintained sufficient usesToRealize p {d} ↔ Draws maintained sufficient usesToRealize p d := by
  constructor
  · intro h
    exact h d (Finset.mem_singleton_self d)
  · intro h e he
    rw [Finset.mem_singleton.1 he]
    exact h

/-- 1. Sentence 5 read on "its record": a protocol draws a distinction exactly when it keeps its record. -/
theorem to_draw_is_to_keep_its_record (one : OneRecordEach maintained sufficient usesToRealize) (p : P) (d : D) :
    Draws maintained sufficient usesToRealize p d ↔
      RecordKept maintained sufficient usesToRealize (maintained p) d := by
  constructor
  · intro h
    exact ⟨⟨p, h⟩, fun a ha => ha p h⟩
  · rintro ⟨-, h⟩
    obtain ⟨recordOf, hr⟩ := one
    exact (hr p d).2 fun a ha => h fun q hq => (hr q d).1 hq ha

/-- More records kept hold at least the same distinctions' records. -/
theorem recordKept_mono {S T : Set Record} (h : S ⊆ T) {d : D}
    (hd : RecordKept maintained sufficient usesToRealize S d) :
    RecordKept maintained sufficient usesToRealize T d := ⟨hd.1, hd.2.trans h⟩

/-- 2. A protocol that draws exactly a family keeps exactly the records that family needs (Auditor 246, `exactKept`,
proved again here on this form's words). -/
theorem what_draws_exactly_a_family_keeps_what_it_needs
    (every : EveryRecordIsDrawn maintained sufficient usesToRealize tested) {p : P} {S : Finset D}
    (h : DrawsExactly maintained sufficient usesToRealize tested p S) :
    maintained p = sourceNeeds maintained sufficient usesToRealize S := by
  apply Set.Subset.antisymm
  · intro a ha q hq
    obtain ⟨T, -, hT, hserve, hneed⟩ := every p a ha
    exact hneed q fun d hd => hq d (h.2 d (hT d hd) (hserve d hd))
  · intro a ha
    exact ha p h.1

/-- 3. A protocol that draws one distinction alone keeps exactly its record. -/
theorem what_draws_one_alone_keeps_its_record
    (every : EveryRecordIsDrawn maintained sufficient usesToRealize tested) {q : P} {d : D}
    (h : DrawsExactly maintained sufficient usesToRealize tested q {d}) :
    maintained q = itsRecord maintained sufficient usesToRealize d := by
  rw [what_draws_exactly_a_family_keeps_what_it_needs every h]
  ext a
  exact ⟨fun ha p hp => ha p ((serves_one_iff p d).2 hp), fun ha p hp => ha p ((serves_one_iff p d).1 hp)⟩

/-- 4. On one protocol, each tested member of a family drawn exactly, with every part drawn alone, has a record of its
own: one that is in its record and that the rest of the family does not need (Auditor 246, `privateOnP`). -/
theorem each_member_has_a_record_the_rest_does_not_need [DecidableEq D]
    (one : OneRecordEach maintained sufficient usesToRealize)
    (every : EveryRecordIsDrawn maintained sufficient usesToRealize tested) {p : P} {S : Finset D}
    (h : DrawsExactly maintained sufficient usesToRealize tested p S)
    (parts : EveryPartDrawnAlone maintained sufficient usesToRealize tested S) {d : D} (hd : d ∈ S)
    (ht : tested d) :
    ∃ a ∈ maintained p, a ∈ itsRecord maintained sufficient usesToRealize d ∧
      a ∉ sourceNeeds maintained sufficient usesToRealize (S.erase d) := by
  obtain ⟨q, hq⟩ := parts (S.erase d) (Finset.erase_subset d S)
  have hnot : ¬ Draws maintained sufficient usesToRealize q d := fun hdraw =>
    Finset.notMem_erase d S (hq.2 d ht hdraw)
  have hp : Draws maintained sufficient usesToRealize p d := h.1 d hd
  have hsub : ¬ itsRecord maintained sufficient usesToRealize d ⊆ maintained q := fun hs =>
    hnot ((to_draw_is_to_keep_its_record one q d).2 ⟨⟨p, hp⟩, hs⟩)
  obtain ⟨a, ha, hna⟩ := Set.not_subset.1 hsub
  refine ⟨a, ha p hp, ha, ?_⟩
  rw [← what_draws_exactly_a_family_keeps_what_it_needs every hq]
  exact hna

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

/-- 5. The form certified by the author on 27 November is this form with its last sentence read wide. -/
theorem the_certified_form_is_sentences_1_to_9_with_the_wide_last_sentence :
    AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon ↔
      Sentences1To9 step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon ∧ SentenceElevenWide step resource calibration C D keptFrag := by
  constructor
  · rintro ⟨⟨o, ho, hne, hcost, p, hp, hx, hd, hparts⟩, hall, hwide⟩
    exact ⟨⟨⟨o, p, ⟨ho, hne, hcost, hp, hx⟩, hd, hparts⟩, fun g => (hall g).1, fun g => (hall g).2.1,
      fun g => ⟨(hall g).2.2.1, (hall g).2.2.2.1⟩, fun g => (hall g).2.2.2.2⟩, hwide⟩
  · rintro ⟨⟨⟨o, p, ⟨ho, hne, hcost, hp, hx⟩, hd, hparts⟩, h5, h6, h7, h8⟩, hwide⟩
    exact ⟨⟨o, ho, hne, hcost, p, hp, hx, hd, hparts⟩,
      fun g => ⟨h5 g, h6 g, (h7 g).1, (h7 g).2, h8 g⟩, hwide⟩

/-- 6. The form of 28 November is sentences 1 to 9 with the last read through sufficient sets. -/
theorem the_form_of_28_November_is_sentences_1_to_9_with_the_last_read_through_sufficient_sets :
    AmendedB06_proposed_bill_on_processes_narrow step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon ↔
      Sentences1To9 step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon ∧ LeavesTheRecorded step resource calibration C D keptFrag
        fun g S t => RecordedBy step resource calibration C D protocols sufficient g S t := by
  constructor
  · rintro ⟨⟨o, ho, hne, hcost, p, hp, hx, hd, hparts⟩, hall, hlast⟩
    exact ⟨⟨⟨o, p, ⟨ho, hne, hcost, hp, hx⟩, hd, hparts⟩, fun g => (hall g).1, fun g => (hall g).2.1,
      fun g => ⟨(hall g).2.2.1, (hall g).2.2.2.1⟩, fun g => (hall g).2.2.2.2⟩, hlast⟩
  · rintro ⟨⟨⟨o, p, ⟨ho, hne, hcost, hp, hx⟩, hd, hparts⟩, h5, h6, h7, h8⟩, hlast⟩
    exact ⟨⟨o, ho, hne, hcost, p, hp, hx, hd, hparts⟩,
      fun g => ⟨h5 g, h6 g, (h7 g).1, (h7 g).2, h8 g⟩, hlast⟩

/-- 7. The certified form gives this one. -/
theorem the_certified_form_gives_B06 (h : AmendedB06_proposed_bill_on_processes step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon) : B06 step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon := by
  obtain ⟨h9, hwide⟩ :=
    (the_certified_form_is_sentences_1_to_9_with_the_wide_last_sentence step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon).1 h
  exact ⟨h9, fun g _ W _ x y _ hk hW t _ => hwide g W x y hk hW t.1 t.2⟩

/-- 8. This form gives the declared form of 14 September. -/
theorem B06_gives_the_form_of_14_September (h : B06 step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    AmendedB06_20260914 (Cont step resource calibration C) D protocols J (fun g p => resource g p.val)
      calibration C actualJoint := by
  obtain ⟨⟨⟨o, p, ⟨ho, hne, hcost, hp, hx⟩, -, -⟩, -⟩, -⟩ := h
  exact ⟨o, ho, hne, hcost, p, hp, hx⟩

/-- 9. The derived sentence: a process that keeps no record costs nothing. From sentence 7 alone. -/
theorem a_process_that_keeps_no_record_costs_nothing (h : Sentence7 resource calibration keptFrag epsilon) :
    FreeOnWords resource calibration keptFrag := by
  intro g w hk
  have h0 : (calibration g (resource g w) : ℝ) = 0 := by
    rw [(h g).2 w, hk, Finset.card_empty, Nat.cast_zero, mul_zero]
  exact NNReal.coe_eq_zero.mp h0

/-- 10. The last sentence at an earlier protocol: what it drew stays as it was. -/
theorem what_an_earlier_protocol_drew_stays (h : B06 step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon) (g : Context) (V W : Word Frag g g)
    (hV : (⟨g, V⟩ : WordFrom Frag g) ∈ protocols g) (x₀ x y : Raw g) (hx : Executes step V x₀ x)
    (hk : keptByFragments keptFrag g W = ∅) (hW : Executes step W x y)
    (t : Task (Cont step resource calibration C g) (D g))
    (ht : Draws (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) ⟨⟨g, V⟩, hV⟩ t) :
    t.1 (APFB01.physicalClass (Cont step resource calibration C g) y) =
      t.1 (APFB01.physicalClass (Cont step resource calibration C g) x) :=
  h.2 g V W x₀ x y hx hk hW t ((to_draw_is_to_keep_its_record (h.1.2.1 g) ⟨⟨g, V⟩, hV⟩ t).1 ht)

/-- 11. The reading through sufficient sets gives the last sentence, wherever each distinction that is drawn at all is
drawn by some protocol that keeps no more than its record. -/
theorem read_through_sufficient_sets_gives_the_last_sentence
    (alone : ∀ (g : Context) (t : Task (Cont step resource calibration C g) (D g)),
      (∃ p, Draws (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) p t) →
        ∃ q, Draws (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) q t ∧
          keptByProtocol protocols keptFrag g q ⊆ itsRecord (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) t)
    (h : LeavesTheRecorded step resource calibration C D keptFrag
      fun g S t => RecordedBy step resource calibration C D protocols sufficient g S t) :
    Sentence10 step resource calibration C D protocols keptFrag sufficient usesToRealize := by
  intro g V W x₀ x y hx hk hW t ht
  obtain ⟨q, ⟨sigma, hs, hsuf, -⟩, hq⟩ := alone g t ht.1
  exact h g V W x₀ x y hx hk hW t ⟨q, sigma, fun a ha => ht.2 (hq (hs ha)), hsuf⟩

/-- 12. And the last sentence gives the reading through sufficient sets, wherever a set of records is sufficient for a
distinction only if the distinctions whose records it holds settle that distinction. -/
theorem the_last_sentence_gives_the_reading_through_sufficient_sets
    (settles : ∀ (g : Context) (p : {p // p ∈ protocols g}) (S : Set (Record g))
      (t : Task (Cont step resource calibration C g) (D g)), sufficient g p S t →
        ∀ a b : APFB01.PhysicalState (Cont step resource calibration C g),
          (∀ u : Task (Cont step resource calibration C g) (D g),
            RecordKept (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) S u → u.1 a = u.1 b) →
            t.1 a = t.1 b)
    (h : Sentence10 step resource calibration C D protocols keptFrag sufficient usesToRealize) :
    LeavesTheRecorded step resource calibration C D keptFrag
      fun g S t => RecordedBy step resource calibration C D protocols sufficient g S t := by
  rintro g V W x₀ x y hx hk hW t ⟨p, S, hS, hsuf⟩
  exact settles g p S t hsuf _ _ fun u hu => h g V W x₀ x y hx hk hW u (recordKept_mono hS hu)

/-- 13. The occupant's protocol keeps exactly the records its family needs, and its bill is epsilon for each. -/
theorem the_occupant_keeps_exactly_what_its_family_needs (h : B06 step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon) :
    ∃ o ∈ actualJoint, o.2.carried.Nonempty ∧ ∃ p ∈ J o.1 o.2.carried,
      (∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val) ∧
        keptByProtocol protocols keptFrag o.1 p =
          sourceNeeds (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) o.2.carried ∧
        (calibration o.1 (resource o.1 p.val) : ℝ) =
          epsilon o.1 * ((keptByFragments keptFrag o.1 p.val.2).card : ℝ) := by
  obtain ⟨⟨⟨o, p, ⟨ho, hne, -, hp, hx⟩, hd, -⟩, -, h6, h7, -⟩, -⟩ := h
  exact ⟨o, ho, hne, p, hp, hx, what_draws_exactly_a_family_keeps_what_it_needs (h6 o.1) hd, (h7 o.1).2 p.val⟩

end Form
end APFB06.SentenceBySentence
