/-
name: APFAuditor_for_the_book_of_B06_and_K1_when_every_member_draws_its_own_record_on_the_one_protocol_who_is_party_to_a_record_and_a_test_that_finds_it_with_no_rule_chosen
title: For the book of B06 and K1: when every member draws its own record on the one protocol, who is party to a record, and a test that finds it with no rule chosen
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 244, 21 December 2026, Closet auditor/244, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. coverage, exactUnion: a protocol that draws exactly its family draws every member exactly when each member listed on a kept record is drawn; and the union form asks also that every member be listed.
 2. uniqueOwn: each member's record is its own.
 3. listing, deletion, actualScore: who is party is the book's list in either mode; and it can be found by taking out a member, or adding one, with no mode chosen, and gives the same score.
 4. singletonForcesJoint: if the book is to be right on the protocols of single members too, a record listing two is a joint one.
note: It is on the book of row 3745. That the tested responses are those of real protocols is not shown. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_B06_and_K1_occupant_first_the_kept_records_give_the_bill_and_K1s_table_the_own_record_gives_K1_and_the_bill_is_the_tables_form_exactly_when_no_kept_record_is_joint

set_option autoImplicit false

open APFPaper5.K1 APFB06.FormsAtRevision1128 APFBuilder.OccupantFirstK1

namespace Auditor244

variable {D R G : Type*} [DecidableEq D]

variable {own : D → R} {of : R → Finset D} {keep : G → Finset R} {g : G} {S : Finset D}

/-- Exact missing implication on the one word. -/
theorem coverage (h : OccupantDrawsExactlyItsFamily of (keep g) S) :
    (∀ d ∈ S, Draws own keep g d) ↔
      ∀ a ∈ keep g, ∀ d ∈ of a, Draws own keep g d := by
  change (keep g).biUnion of = S at h
  subst S
  constructor
  · exact fun H a ha d hd => H d (Finset.mem_biUnion.mpr ⟨a,ha,hd⟩)
  · intro H d hd
    obtain ⟨a,ha,hda⟩ := Finset.mem_biUnion.mp hd
    exact H a ha d hda

/-- Containment alone is weaker than the displayed union equality. -/
theorem exactUnion (h : ∀ a ∈ keep g, of a ⊆ S) :
    OccupantDrawsExactlyItsFamily of (keep g) S ↔
      ∀ d ∈ S, ∃ a ∈ keep g, d ∈ of a := by
  constructor
  · intro e d hd
    change (keep g).biUnion of = S at e
    exact Finset.mem_biUnion.mp (e.symm ▸ hd : d ∈ (keep g).biUnion of)
  · intro covers
    apply Finset.ext
    intro d
    rw [Finset.mem_biUnion]
    exact ⟨fun ⟨a,ha,hd⟩ => h a ha hd, covers d⟩

omit [DecidableEq D] in
/-- The singleton row for each member is already enough for injectivity. -/
theorem uniqueOwn (h : EveryRecordIsOfAFamily own of) : OneRecordEach own := by
  intro d e v
  have l : d ∈ of (own d) := by rw [h.1]; exact Finset.mem_singleton_self _
  rw [v,h.1] at l
  exact Finset.mem_singleton.mp l

variable [Fintype D]

theorem listing (mode : R → Bool) (a : R) (d : D) :
    PartyTo (keepsB (fun i r => decide (i ∈ of r)) mode) d a ↔ d ∈ of a := by
  rw [partyTo_book_iff, decide_eq_true_eq]

/-- If the same family book is exact on the row-330 singleton witnesses,
a record shared in the any-party sense cannot list two of those members. -/
theorem singletonForcesJoint (h : EveryRecordIsOfAFamily own of)
    (parts : EveryPartDrawnAlone own keep S) (mode : R → Bool)
    (a : R) (d : D) (hd : d ∈ S) (ha : d ∈ of a)
    (many : 1 < (of a).card)
    (realized : ∀ g' : G, keep g' = {own d} →
        keepsB (fun i r => decide (i ∈ of r)) mode {d} a = true → a ∈ keep g') :
    mode a = true := by
  obtain ⟨g',eg⟩ := parts d hd
  by_contra no
  have r : a ∈ keep g' := realized g' eg (by
    unfold keepsB
    rw [if_neg no]
    exact decide_eq_true ⟨d,Finset.mem_singleton_self _,decide_eq_true ha⟩)
  rw [eg] at r
  rw [Finset.mem_singleton.mp r,h.1,Finset.card_singleton] at many
  exact (lt_irrefl _ many).elim

omit [Fintype D] in
/-- For a concrete full-family response, test a listed party by deleting it.
No shared/joint mode or monotonicity is needed. An unlisted addition must
never switch this record on. We only compare the same returned record. -/
theorem deletion (actual : Finset D → R → Bool) (a : R)
    (full : actual S a = true) (inside : of a ⊆ S)
    (needed : ∀ i ∈ of a, actual (S.erase i) a = false)
    (outside : ∀ i, i ∉ of a → ∀ T, actual (insert i T) a = true → actual T a = true)
    (i : D) : PartyTo actual i a ↔ i ∈ of a := by
  constructor
  · rintro ⟨T,ht,hf⟩
    by_contra e
    exact Bool.false_ne_true (hf.symm.trans (outside i e T ht))
  · intro m
    exact ⟨S.erase i,by rw [Finset.insert_erase (inside m)]; exact full,needed i m⟩

variable [Fintype R] [DecidableEq R]

/-- An actual response on all tested subfamilies needs only these two
sensitivity checks on the records of this protocol. No mode is assumed. -/
theorem actualScore (eps : ℚ) (actual : Finset D → R → Bool)
    (full : ∀ a ∈ keep g, actual S a = true)
    (inside : ∀ a ∈ keep g, of a ⊆ S)
    (needed : ∀ a ∈ keep g, ∀ i ∈ of a, actual (S.erase i) a = false)
    (outside : ∀ a ∈ keep g, ∀ i, i ∉ of a → ∀ T,
      actual (insert i T) a = true → actual T a = true)
    (mode : R → Bool) :
    partyScore (fun a => if a ∈ keep g then (eps : ℝ) else 0) actual =
    partyScore (fun a => if a ∈ keep g then (eps : ℝ) else 0)
      (keepsB (fun i a => decide (i ∈ of a)) mode) := by
  rw [partyScore_book]
  funext i j
  unfold partyScore atomTable
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ keep g
  · have m (t : D) : partyMark actual t a = decide (t ∈ of a) := by
      have v := deletion actual a (full a ha) (inside a ha) (needed a ha) (outside a ha) t
      apply Bool.eq_iff_iff.mpr
      simpa only [partyMark, decide_eq_true_eq] using v
    rw [m i,m j]
  · simp [ha]

end Auditor244
