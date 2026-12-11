/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-03; not gated, not reviewed,
 not released)
name: APFB02_each_candidate_form_of_B02s_current_wording_gives_B02_as_it_stood_so_every_theorem_on_the_older_form_holds_under_whichever_form_the_author_names
title: Each candidate form of B02's current wording gives B02 as it stood, so every theorem on the older form holds under whichever form the author names
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. B02SourceMeaning (Def_APF_B02_DeclaredInput, B02 as it stood before the amendment).
 The candidates for B02's current wording named in question 1 of the fix-it plan: B02SourceMeaning_r2
 (Def_APF_B02_DeclaredInput_r2_proposed), B02SourceMeaning_r2_whole (Def_APF_B02_DeclaredInput_r2_whole_proposed)
 and AmendedB02_20261114 (Def_APF_B02_DeclaredInput_r2). Also B02SourceMeaning_r3 and B02SourceMeaning_r3_whole
 (Def_APF_B02_DeclaredInput_r3_proposed, Def_APF_B02_DeclaredInput_r3_whole_proposed). The existing
 first_sentence_of_r2_init and first_sentence_of_r2_whole (Thm_APFB02_r2_carries_first_sentence). Work-list item
 T6 of the fix-it plan, version 2.
status: Every statement is about SUPPLIED data. Nothing here says which B02 form is of record: that is the
 author's question 1. Nothing here installs a form.
statement: in words. On the same data, each of the following gives B02 as it stood:
 1. B02SourceMeaning_r2;
 2. AmendedB02_20261114;
 3. B02SourceMeaning_r3;
 4. B02SourceMeaning_r3_whole.
 With first_sentence_of_r2_whole and first_sentence_of_r2_init, already in the tree, every candidate for
 question 1 gives it.
note: Each candidate's first conjunct is B02 as it stood, word for word: named in r2 and r2_init, written out in
 r2_whole, the amendment of 14 November, and r3_whole. So each proof is a projection. The converse fails:
 Thm_APFB02_the_amended_B02_on_the_supplied_worlds_..., world T, meets B02 as it stood and fails the amendment.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APF_B02_DeclaredInput
import Definitions.Def_APF_B02_DeclaredInput_r2
import Definitions.Def_APF_B02_DeclaredInput_r3_proposed
import Definitions.Def_APF_B02_DeclaredInput_r3_whole_proposed

set_option autoImplicit false

universe uG uX uQ uP uR

namespace APFB02.AsItStood

variable {Context : Type uG} {X : Context → Type uX} {Q : Context → Type uQ}
  {P : Context → Type uP} {Record : Context → Type uR}
  (Cont : (g : Context) → X g → Q g → Prop)
  (Delta : (g : Context) → (X g → Bool) → Prop)
  (maintained : (g : Context) → P g → Record g → Prop)
  (sufficient : (g : Context) → P g → (Record g → Prop) →
    {d : X g → Bool // Delta g d} → Prop)
  (usesToRealize : (g : Context) → P g →
    {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop)

/-- 1. B02's proposed r2 form gives B02 as it stood. -/
theorem of_r2 (h : B02SourceMeaning_r2 Cont Delta maintained sufficient usesToRealize) :
    B02SourceMeaning Cont Delta maintained sufficient usesToRealize :=
  h.1

/-- 2. B02 as amended on 14 November gives B02 as it stood. -/
theorem of_amended_20261114
    (h : AmendedB02_20261114 Cont Delta maintained sufficient usesToRealize) :
    B02SourceMeaning Cont Delta maintained sufficient usesToRealize :=
  h.1

/-- 3. B02's proposed r3 form gives B02 as it stood. -/
theorem of_r3 (h : B02SourceMeaning_r3 Cont Delta maintained sufficient usesToRealize) :
    B02SourceMeaning Cont Delta maintained sufficient usesToRealize :=
  h.1.1

/-- 4. B02's proposed r3 form, written whole, gives B02 as it stood. -/
theorem of_r3_whole (h : B02SourceMeaning_r3_whole Cont Delta maintained sufficient usesToRealize) :
    B02SourceMeaning Cont Delta maintained sufficient usesToRealize :=
  h.1.1

end APFB02.AsItStood
