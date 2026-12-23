/-
name: APFVoid_ThePartsOfTheOriginalFamilyTheirRecordsAndTheProtocolThatKeepsJustThem
title: The parts of the original family, their records, and the protocol that keeps just them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 distinction, key, family: the three distinctions and their records, and a part. serves, needs, keeper, keeps: which protocols serve a part, what every one of them keeps, and one that keeps no more.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFOne_with_actual_use_using_a_record_can_fail_and_the_one_world_still_meets_every_declared_form_and_the_proposed_reduced_B06_at_both_occupants
import Definitions.Def_APFVoid_SevenAnswersThatForetellWhatIsAllowedAfterTheOriginalService
import Theorems.Thm_APFVoid_after_any_original_aligned_service_four_omission_trials_and_three_cell_answers_foretell_whether_any_original_word_is_allowed

set_option autoImplicit false

namespace Astra.FamilyNecessity310

open APFOne

open APFOne.TicksBeforePair (site)

open APFPaper5.K1 APFPaper1.Continuation

open Astra.SaturatedHistories (Carried record pairAddress)

abbrev Index := Fin 3

def distinction : Index → Dist gTwo := ![dGridTwo site, dMarksTwo 0, dMarksTwo 1]

def key : Index → Rec gTwo := ![record .pair, record .first, record .second]

noncomputable def family (S : Finset Index) := S.image distinction

abbrev serves (q : Pr gTwo) (S : Finset Index) :=
  SourceServes (maint gTwo) (suff gTwo) (usesActual gTwo) q (family S)

abbrev needs (S : Finset Index) :=
  sourceNeeds (maint gTwo) (suff gTwo) (usesActual gTwo) (family S)

/-- The established original parts protocol for precisely the requested distinctions. -/
noncomputable def keeper (S : Finset Index) : Pr gTwo :=
  pPartTwo site (decide (dGridTwo site ∈ family S))
    (Finset.univ.filter fun j => dMarksTwo j ∈ family S)

open APFOne.FirstPairRecord (start)

open Seeker.Probes310 (extend word)

noncomputable abbrev keeps := sourceKeeps (maint gTwo) (suff gTwo) (usesActual gTwo) distinction

end Astra.FamilyNecessity310
