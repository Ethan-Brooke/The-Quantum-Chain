/-
name: APFVoid_TheSignedTotalOfAListAndItsReversal
title: The signed total of a list and its reversal
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 037, signed multiplicity from two gate checks (Closet void/rail-families-096), 23 December 2026, 14:08. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: total, flip, opposite, turned, balanced, (an instance), spacing, stable, pack, left, right. And a delay that is midway.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_RowsOfTwoSettingsLoadedOnOneFlight
import Theorems.Thm_APFVoid_On_096_any_list_of_settings_loaded_one_row_after_another_on_one_flight_is_prepared_for_three_units_and_two_lists_have_the_same_paid_futures_exactly_when_their_laps_agree

set_option autoImplicit false

noncomputable section

namespace Astra.FamilyRule096

open APFPaper1.Continuation APFOne

open FamilyFlight096

open UnitSeats096 (Seat val)

open LocalFlights096 (duration)

def total (l : Plan) : ℤ := (l.map fun p => val p.1+val p.2).sum

def flip (a : Seat) : Seat := ⟨2-a.val,by omega⟩

def opposite (p : Row) : Row := (flip p.1,flip p.2)

def turned (l : Plan) := l.map opposite

def balanced (f : Clock) := f 0 + f 2 = 2*f 1

instance (f : Clock) : Decidable (balanced f) := inferInstanceAs (Decidable (f 0 + f 2 = 2*f 1))

def spacing (f : Clock) : ℤ := (f 2:ℤ) - f 1

/-- Reversing each incoming sign must respect indistinguishability, at each fixed width.
    This makes no choice of operation on output labels. -/
def stable (C : NNReal) (f : Clock) : Prop := ∀ l r : Plan,
  l.length=r.length → agrees C f l r → agrees C f (turned l) (turned r)

def pack (a : Seat) (n : ℕ) := List.replicate n ((a,1) : Row)

def left (f : Clock) := pack 1 (f 0) ++ pack 2 (f 1) ++ pack 0 (f 2)

def right (f : Clock) := pack 2 (f 0) ++ pack 0 (f 1) ++ pack 1 (f 2)

end Astra.FamilyRule096
