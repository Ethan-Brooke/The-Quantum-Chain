/-
name: APFAuditor_a_protocol_that_draws_exactly_its_family_keeps_exactly_what_the_family_needs_and_the_tested_answer_is_the_kept_set_of_the_parts_own_protocol
title: A protocol that draws exactly its family keeps exactly what the family needs, and the tested answer is the kept set of the part's own protocol
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 246, 21 December 2026, Closet auditor/246, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. A bound letter is renamed, as the gate asks. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. exactKept: the kept set is what the family needs.
 2. exactResponse: a member's own record is kept by a part's exact protocol exactly when the member is in the part.
 3. actualResponse: so the table's answers are what such protocols keep.
note: It uses that every record is drawn by some tested member. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFAuditor_on_the_one_protocol_that_draws_exactly_its_family_each_tested_member_has_a_record_the_rest_does_not_need_and_K1s_table_there_is_bilinear_and_faithful
import Definitions.Def_APFAuditor_WhetherAFamilyNeedsARecordOfTheOneProtocol

set_option autoImplicit false

open APFPaper1.Source APFPaper5.K1

namespace Auditor246

variable {D P R : Type*} [DecidableEq D] {M : P → Set R}
  {A : P → Set R → D → Prop} {Us : P → D → Set R → Prop}
  {test : D → Prop} {S : Finset D} {p : P}

omit [DecidableEq D] in
/-- The set equality uses EveryRecordIsDrawn in its sourceNeeds sense. -/
theorem exactKept (used : EveryRecordIsDrawn M A Us test)
    (h : DrawsExactly M A Us test p S) : M p = sourceNeeds M A Us S := by
  ext r
  constructor
  · intro hr
    obtain ⟨T,_,ht,hs,need⟩ := used p r hr
    have sub : T ⊆ S := fun d hd => h.2 d (ht d hd) (hs d hd)
    exact sourceNeeds_mono M A Us sub need
  · intro need
    exact need p h.1

/-- A fixed witness record reads its own member on every exact part protocol. -/
theorem exactResponse (one : OneRecordEach M A Us) (used : EveryRecordIsDrawn M A Us test)
    (h : DrawsExactly M A Us test p S) (parts : EveryPartDrawnAlone M A Us test S)
    (i : ↥S) (tested : test i.val) :
    ∃ r ∈ M p, ∀ (T : Finset D), T ⊆ S → ∀ q,
      DrawsExactly M A Us test q T → (r ∈ M q ↔ i.val ∈ T) := by
  obtain ⟨r,hr,alone,rest⟩ := privateOnP one h parts i tested
  refine ⟨r,hr,?_⟩
  intro T sub q hq
  constructor
  · intro kept
    rw [exactKept used hq] at kept
    by_contra absent
    apply rest
    refine sourceNeeds_mono M A Us ?_ kept
    intro d hd
    let j : ↥S := ⟨d,sub hd⟩
    refine Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,rfl⟩
    intro e
    have he : d = i.val := congrArg Subtype.val e
    exact absent (he ▸ hd)
  · intro hi
    exact sameProtocol hq _ hi alone

/-- On every exact witness the tested response agrees with the actual whole kept set. -/
theorem actualResponse (used : EveryRecordIsDrawn M A Us test)
    (K : Finset R) (T : Finset ↥S) (r : ↥K) (q : P)
    (hq : DrawsExactly M A Us test q (T.image (fun i => i.val))) :
    responses M A Us S K T r = true ↔ r.val ∈ M q := by
  rw [exactKept used hq]
  unfold responses sourceKeeps
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

end Auditor246
