/-
name: APFAuditor_on_the_one_protocol_that_draws_exactly_its_family_each_tested_member_has_a_record_the_rest_does_not_need_and_K1s_table_there_is_bilinear_and_faithful
title: On the one protocol that draws exactly its family, each tested member has a record the rest does not need, and K1's table there is bilinear and faithful
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 246, 21 December 2026, Closet auditor/246, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. A bound letter is renamed, as the gate asks. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 In B06's installed words, on sets of records.
 1. sameProtocol, privateOnP: what each member needs is kept on that protocol, and each tested member has a record there of its own.
 2. sourceTableOnP: if the protocol's bill is a finite set of records, the party table on it is bilinear, with a diagonal that is nought only for nought.
note: Each member is asked to be tested. It is the source meaning, as in amendment_20261120. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_WhetherAFamilyNeedsARecordOfTheOneProtocol

set_option autoImplicit false

open APFPaper1.Source APFPaper5.K1

namespace Auditor246

variable {D P R : Type*} [DecidableEq D] {M : P → Set R}
  {A : P → Set R → D → Prop} {Us : P → D → Set R → Prop}
  {test : D → Prop} {S : Finset D} {p : P}

omit [DecidableEq D] in
theorem sameProtocol (h : DrawsExactly M A Us test p S) :
    ∀ d ∈ S, sourceNeeds M A Us {d} ⊆ M p := by
  intro d hd r hr
  apply hr p
  intro e he
  rw [Finset.mem_singleton.mp he]
  exact h.1 d hd

/-- The deletion witnesses can be different protocols. The selected record is on p. -/
theorem privateOnP (one : OneRecordEach M A Us)
    (h : DrawsExactly M A Us test p S) (parts : EveryPartDrawnAlone M A Us test S)
    (i : ↥S) (tested : test i.val) :
    ∃ r ∈ M p, r ∈ sourceNeeds M A Us {i.val} ∧
      r ∉ sourceNeeds M A Us ((Finset.univ.erase i).image (fun j : ↥S => j.val)) := by
  obtain ⟨own,law⟩ := one
  obtain ⟨q,hq⟩ := parts (S.erase i.val) (Finset.erase_subset _ _)
  have bad : ¬ own i.val ⊆ M q := by
    intro sub
    exact Finset.notMem_erase _ _ (hq.2 _ tested ((law q _).mpr sub))
  obtain ⟨r,hr,absent⟩ := Set.not_subset.mp bad
  refine ⟨r,(law p _).mp (h.1 _ i.property) hr,?_,?_⟩
  · intro t ht
    exact (law t _).mp (ht _ (Finset.mem_singleton_self _)) hr
  · intro needs
    apply absent
    apply needs q
    intro d hd
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
    exact hq.1 _ (Finset.mem_erase.mpr
      ⟨fun e => (Finset.mem_erase.mp hj).1 (Subtype.ext e),j.property⟩)

/-- Only the finite K of the original p is scored. No finiteness of the world of records. -/
theorem sourceTableOnP (one : OneRecordEach M A Us)
    (h : DrawsExactly M A Us test p S) (parts : EveryPartDrawnAlone M A Us test S)
    (tested : ∀ i ∈ S, test i) (K : Finset R) (bill : M p = (↑K : Set R))
    (eps : ℝ) (pos : 0 < eps) :
    IsBilinear (VP := ↥S → ℝ) (VE := ↥S → ℝ)
      (tableForm (partyScore (fun _ : ↥K => eps) (responses M A Us S K))) ∧
    FaithfulNonnegDiagonal (tableForm (partyScore (fun _ : ↥K => eps) (responses M A Us S K)))
      (LinearEquiv.refl ℝ (↥S → ℝ)) := by
  apply partyScore_meets_K1_of_own_record _ (fun _ => pos.le)
  intro i
  obtain ⟨r,hr,alone,rest⟩ := privateOnP one h parts i (tested i.val i.property)
  have hp := source_own_record_of_alone_not_rest M A Us (fun j : ↥S => j.val) i r alone rest
  rw [bill] at hr
  exact ⟨⟨r,hr⟩,pos,hp.1,hp.2⟩

end Auditor246
