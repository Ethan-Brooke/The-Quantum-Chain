/-
name: APFAuditor_in_B06s_words_the_exact_drawer_of_a_member_comes_from_two_of_its_sentences_and_what_an_earlier_word_recorded_needs_only_a_set_that_serves
title: In B06's words the exact drawer of a member comes from two of its sentences, and what an earlier word recorded needs only a set that serves
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 252, 21 December 2026, Closet auditor/252, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. onCarried: for a member of the carried family, a protocol that draws it and keeps exactly its record follows from two sentences, with no comparing of bills.
 2. prefixBook: with a protocol that keeps exactly the earlier word's book, "recorded" says that some part of the book serves the member and is used.
 3. enoughInCore: it is enough that a member's compulsory record holds a set that serves.
note: It is on row 3761's typing of B06. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFB06_B06_sentence_by_sentence_what_it_gives_how_it_stands_to_the_form_certified_on_27_November_and_when_the_readings_of_its_last_sentence_agree

set_option autoImplicit false

namespace Auditor252

open APFPaper1.Source APFB06.SentenceBySentence

variable {D P R : Type*} {m : P → Set R}
  {s : P → Set R → D → Prop} {u : P → D → Set R → Prop} {tested : D → Prop}

/-- On the original family the exact drawer follows from 6 and 9.
No comparison of bills or separate minimization is used. -/
theorem onCarried (h6 : EveryRecordIsDrawn m s u tested) {T : Finset D}
    (h9 : EveryPartDrawnAlone m s u tested T) {d : D} (hd : d ∈ T) :
    ∃ p, Draws m s u p d ∧ m p = itsRecord m s u d := by
  obtain ⟨p, h⟩ := h9 {d} (Finset.singleton_subset_iff.mpr hd)
  exact ⟨p, (serves_one_iff _ _).1 h.1, what_draws_one_alone_keeps_its_record h6 h⟩

/-- A protocol with exactly the prefix book suffices. Its own drawing
also witnesses use of a sufficient subset. No global exact drawer needed. -/
theorem prefixBook (h5 : OneRecordEach m s u) {K : Set R} {p : P} (eq : K = m p) (d : D) :
    RecordKept m s u K d ↔ ∃ A, A ⊆ K ∧ s p A d ∧ u p d A := by
  subst K
  exact (to_draw_is_to_keep_its_record h5 p d).symm

/-- A smaller certificate for the direction in theorem 11. It suffices
that the compulsory record contains a sufficient set, whoever can use it. -/
theorem enoughInCore
    (core : ∀ t, (∃ p, Draws m s u p t) →
      ∃ p A, A ⊆ itsRecord m s u t ∧ s p A t)
    {K : Set R} {d : D} (h : RecordKept m s u K d) :
    ∃ p A, A ⊆ K ∧ s p A d := by
  obtain ⟨p,A,ha,hs⟩ := core d h.1
  exact ⟨p,A,ha.trans h.2,hs⟩

end Auditor252
