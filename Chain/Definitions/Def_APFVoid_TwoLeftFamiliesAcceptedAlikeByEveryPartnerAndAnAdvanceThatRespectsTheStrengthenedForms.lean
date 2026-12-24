/-
name: APFVoid_TwoLeftFamiliesAcceptedAlikeByEveryPartnerAndAnAdvanceThatRespectsTheStrengthenedForms
title: Two left families accepted alike by every partner, and an advance that respects the strengthened forms
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 054, what the 096 reference can still tell once two families are one form (Closet void/forms-096), 23 December 2026, 21:15. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: accepts, respects. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoFamiliesComparedWithAndWithoutOneMoreCommonReading
import Definitions.Def_APFVoid_TheSignedTotalOfALeftFamilyAtOneGate
import Theorems.Thm_APFVoid_Two_families_compared_again_after_each_one_common_reading_is_put_into_both_are_told_by_their_signed_counts_and_no_more_as_in_every_common_surrounding
import Theorems.Thm_APFVoid_On_096_two_single_partners_read_the_two_signed_gate_totals_of_a_left_family_and_against_every_partner_the_signal_tells_no_more_than_those_two

set_option autoImplicit false

noncomputable section

namespace Astra.Transfer054

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W kept)

open Divide047 (point)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot laps)

open LiveRounds096 (three four)

open NativeGuard096 (data)

open TwoInputs096 (Phase Pair lamp)

open Banks096 (onBoth held)

open SameStop096 (Ends)

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open APFBuilder.FamiliesAsForms LawsOfForm

open Width053 (ref sig ends)

open Exchange053 (word)

open Line096 (Try)

open Test053 (fits)

open LevelTrial096 (portsOf)

open Draw054 (gates draw)

open Context054 (stable)

open JointReading096 (score)

variable (T : Outs 1 → List (Hold 1)) (hT : ∀ o, Tests (T o) o)

def accepts (k : ℕ) (a c : Family) := ∀ (b : Family), b.length≤2 →
  ∀ u v, fits a b u → fits c b v → ∀ C, point C (word k a b u)=point C (word k c b v)

def respects (k : ℕ) := ∀ (a c : Family), a.length≤2 → c.length≤2 →
  stable T (draw a) (draw c) → ∀ (b : Family), b.length≤2 →
  ∀ u v, fits a b u → fits c b v → Rim054.agree (word k a b u) (word k c b v)

include hT

end Astra.Transfer054
