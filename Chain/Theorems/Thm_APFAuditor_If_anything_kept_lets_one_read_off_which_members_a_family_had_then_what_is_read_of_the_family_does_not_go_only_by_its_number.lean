/-
name: APFAuditor_If_anything_kept_lets_one_read_off_which_members_a_family_had_then_what_is_read_of_the_family_does_not_go_only_by_its_number
title: If anything kept lets one read off which members a family had then what is read of the family does not go only by its number
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 303, private checks notified for research intake by Auditor 304 (Closet auditor/303), 23 December 2026, 15:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 enlarged, different, receipt, sameProduct: shown on two families of the same size and the same number.
note: It is a test at one cut, the one at which the family sentence is used. A description of a trial is not of itself something kept. P10 is not claimed derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AMarkAndItsReverseAsOneFamily
import Theorems.Thm_APFAuditor_What_is_read_of_a_family_of_pairs_goes_only_by_the_numbers_of_the_pairs_exactly_when_one_right_mark_at_rest_at_a_time_it_does_so_with_any_other_pairs_standing_by
import Definitions.Def_APFAuditor_AReadingOfOneLeftFamilyAgainstOneMarkAtRestWithOtherPairsStandingBy

set_option autoImplicit false

namespace APFAuditor.Retention303

open APFSib.Nowhere APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether

variable {W Uo V : Type} [DecidableEq W]

/-- A decoder and any extra state kept in the experiment are tested together. -/
theorem enlarged (F : Family W → Uo) (G : Family W → V) :
    OnlyThrough (fun s => (F s,G s)) ↔ OnlyThrough F ∧ OnlyThrough G := by
  constructor
  · intro h
    exact ⟨fun s t e => congrArg Prod.fst (h s t e),fun s t e => congrArg Prod.snd (h s t e)⟩
  · rintro ⟨h,k⟩ s t e
    exact Prod.ext (h s t e) (k s t e)

theorem different :
    (balanced rest).card = 2 ∧ (balanced (knock rest)).card = 2 ∧
    number (balanced rest) = number (balanced (knock rest)) ∧
    balanced rest ≠ balanced (knock rest) := by
  refine ⟨by simp [balanced],by simp [balanced],?_,?_⟩
  · funext k
    cases k
    simp only [balanced,number_add,Pi.add_apply,number_one]
    decide
  · intro h
    have a : ((),rest) ∈ balanced rest := by simp [balanced]
    rw [h] at a
    revert a
    simp only [balanced,Multiset.mem_add,Multiset.mem_singleton]
    decide

/-- No fixed decoder of a retained unordered input can be present even
just on these two trials if the complete output obeys OnlyThrough. -/
theorem receipt (F : Family Unit → Uo) (read : Uo → Family Unit)
    (first : read (F (balanced rest)) = balanced rest)
    (second : read (F (balanced (knock rest))) = balanced (knock rest)) :
    ¬ OnlyThrough F := by
  intro h
  exact different.2.2.2 (first.symm.trans
    ((congrArg read (h _ _ different.2.2.1)).trans second))

/-- At fixed right family even a perfect final observation of the entire
product number cannot distinguish the two inputs. -/
theorem sameProduct (t : Family W) :
    number (together (balanced rest) t) = number (together (balanced (knock rest)) t) := by
  funext p
  rw [APFSib.Nowhere.its_number,APFSib.Nowhere.its_number,different.2.2.1]

end APFAuditor.Retention303
