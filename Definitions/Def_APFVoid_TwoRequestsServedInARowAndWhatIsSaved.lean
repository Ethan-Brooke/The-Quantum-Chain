/-
name: APFVoid_TwoRequestsServedInARowAndWhatIsSaved
title: Two requests served in a row, and what is saved
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 required: what every serving protocol keeps. smallMaint, smallSuff, smallUse, table: the same on the three records, and the party table. request, serial, price, saving, indicator: one request, two in a row, the bill, and what is saved.
 readPrice: the bill read from trials.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFPaper5_K1_own_record_family_identity_exchange
import Definitions.Def_APFVoid_ThePartsOfTheOriginalFamilyTheirRecordsAndTheProtocolThatKeepsJustThem
import Theorems.Thm_APFVoid_each_part_of_the_original_family_needs_exactly_its_own_records_and_the_least_bill_is_one_unit_for_each_and_after_the_service_nothing_new_is_paid

set_option autoImplicit false

namespace Astra.JointRequestK1

open APFOne APFPaper1.Continuation APFPaper5.K1

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open Astra.FamilyNecessity310 (Index key distinction family keeper necessity key_injective)

open Astra.SaturatedHistories (pairAddress parts)

abbrev required (g : APFOne.Ctx) := sourceNeeds (maint g) (suff g) (usesActual g)

/-- Restrict record coordinates to the three named keys while retaining all original protocols. -/
def smallMaint (q : Pr gTwo) : Set Index := key ⁻¹' maint gTwo q

def smallSuff (q : Pr gTwo) (A : Set Index) (i : Index) := suff gTwo q (key '' A) (distinction i)

def smallUse (q : Pr gTwo) (i : Index) (A : Set Index) := usesActual gTwo q (distinction i) (key '' A)

noncomputable abbrev table (ε : ℝ) :=
  sourcePartyScore (fun _ : Index => ε) smallMaint smallSuff smallUse id

abbrev LocalWord := Word Fr gTwo gTwo

noncomputable def request (S : Finset Index) : LocalWord :=
  parts (decide (dGridTwo site ∈ family S)) (Finset.univ.filter fun j => dMarksTwo j ∈ family S)

noncomputable def serial (S T : Finset Index) : LocalWord := (request S).append (request T)

noncomputable def price (ε : ℝ) (w : LocalWord) : ℝ := ε * (charge w).card

noncomputable def saving (ε : ℝ) (S T : Finset Index) : ℝ :=
  price ε (request S) + price ε (request T) - price ε (serial S T)

def indicator (S : Finset Index) (i : Index) : ℝ := if i ∈ S then 1 else 0

/-- Count separate omission offers at the same bound, using the original continuation rule. -/
noncomputable def readPrice (ε : ℝ) (w : LocalWord) : ℝ :=
  ε * (Fixed097.failedAt Fixed097.native w).card

end Astra.JointRequestK1
