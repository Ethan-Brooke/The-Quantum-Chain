/-
name: APFVoid_TheWireThatReadsAnyTableOfTheSixExchangeBlindReadings
title: The wire that reads any table of the six exchange-blind readings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 row, gated, testWire: the table read by the lit cell under the diagonal bit. inspect: that wire with one question.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheThirtyTwoKnocksTheSixReadingsAndHowManyCross
import Definitions.Def_APFVoid_TheAgreementBitTheLabelOfTheLiveSumOrDifferenceTheWireThatWritesThePairAndTheTableOfPairs
import Theorems.Thm_APFVoid_a_yes_or_no_of_the_exchange_blind_delivery_that_crosses_on_more_than_twenty_four_of_the_thirty_two_knocks_or_on_five_named_ones_crosses_on_all
import Theorems.Thm_APFVoid_given_only_which_member_takes_which_test_a_fixed_wire_reads_the_signs_already_there_and_writes_one_pair_of_labels_that_the_older_trial_allows

set_option autoImplicit false

namespace Astra.Interactions316

open LawsOfForm APFOne APFPaper1.Continuation Astra.CommonRead316

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead wireAt runAt see)

open Astra.ExchangeMates316 Astra.KnockAfterKeeper316 Astra.SumKeeper316

open Astra.HeldCross316

def row (tag : Bool) (h : Fin 4) : Fin 6 :=
  if h = lamp (leftSign,rightSign) then 0 else if h = lamp (move false east) then 1 else
  if h = lamp west then (if tag then 2 else 3) else (if tag then 4 else 5)

def gated (f : Fin 6 → Bool) (d : Bool) := askGate (f ∘ row d)

def testWire (f : Fin 6 → Bool) : Lead := (fun _ => .cross .blank,fun _ =>
  SettingOnly316.mux (Gate.pin 16).expr (gated f true).expr (gated f false).expr)

def inspect (f : Fin 6 → Bool) : Local := (wireAt (testWire f)).append (Astra.RawCrossed316.query 0)

end Astra.Interactions316
