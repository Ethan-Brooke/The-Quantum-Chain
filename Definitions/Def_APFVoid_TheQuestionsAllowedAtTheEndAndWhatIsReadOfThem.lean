/-
name: APFVoid_TheQuestionsAllowedAtTheEndAndWhatIsReadOfThem
title: The questions allowed at the end and what is read of them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Profile, answers, read, rows. Alternative trials, each at four units.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheReferenceAndTheSignalOnTheTwoWays
import Theorems.Thm_APFVoid_A_reference_flown_on_the_first_way_beside_the_signal_keeps_the_number_of_rows_and_lists_agree_in_every_paid_future_exactly_when_both_their_width_and_their_total_agree

set_option autoImplicit false

noncomputable section

namespace Astra.RailReading096

open APFPaper1.Continuation APFOne

open FamilyFlight096 (Plan)

open FamilyRule096 (total)

open RailReference096 (withReference signal reference)

open EmissionMultiplicity (source)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal)

/-- Members of this set are admitted spatial probes including the full prefix.
    Its input is the terminal profile, with no row count or settings. -/
abbrev Profile := Bool → Set ℕ

def answers (C : NNReal) (l : Plan) : Profile := fun way =>
  {n | ∃ s, InClass C gTwo source ⟨gTwo,(withReference l).append
    (.single (probe way (diagonal (if way then (n:ℤ) else -(n:ℤ))) s))⟩}

def read (A : Profile) : ℤ := (Int.ofNat (sSup (A false))-Int.ofNat (sSup (A true)))/2

def rows (A : Profile) := (sSup (A true)-2)/4

end Astra.RailReading096
