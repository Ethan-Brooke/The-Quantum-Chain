/-
name: APFAuditor_FourPositiveQuestionsAtACutAndTheOneSeriesJudgedByThem
title: Four positive questions at a cut, and the one series judged by them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: definitions only.
statement: in words.
 lit, fourBits: whether a question at a cell is allowed, at four cells. fourProbeTest: the series judged by those four. physical: a receiver as a word.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AnyFixedNativeContinuationUsedAgainAndAgainAndTheTableReadOffIt
import Theorems.Thm_APFAuditor_the_same_holds_for_any_fixed_native_continuation_that_passes_the_one_series_with_no_table_given_for_what_it_does

set_option autoImplicit false

namespace Seeker.Audit236

open Seeker.Cancel321

open Seeker.Effects321 Seeker.Duty321

open Seeker.Trial320

open Seeker.Other319 (mirror lead)

open Seeker.Serial319 (fine doubleRoom doubleWord)

open Seeker.Pack320 Seeker.Meet317

open Seeker.Close318

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open Astra.RecordRefinement316 Astra.Apparatus316

open APFSib.JointSheets

open Seeker.Frame194 (swapCtx exchangeRoom)

variable {t : Room} {v : Offer}

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)

open APFOne.OccupiedFlight (charge charge_append)

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Return (cls satisfies)

open Seeker.Price086 (bill86)

variable {y : Room}

open Whole335 Cycle326 Contact326

open Seeker.Void318

def lit (C : NNReal) (x : Room) (w : Offer) (i : Fin 18) :=
  remaining C x w ⟨gTwo,cellTest90 i⟩

def fourBits (C : NNReal) (x : Room) (v w : Offer) :=
  (lit C x v 4 ↔ lit C x w 4) ∧ (lit C x v 8 ↔ lit C x w 8) ∧
  (lit C x v 13 ↔ lit C x w 13) ∧ (lit C x v 17 ↔ lit C x w 17)

def fourProbeTest (C : NNReal) (hr : Respects C) (x : Room) (w : Offer)
    (s : Room) (u : Offer) :=
  (∀ n : ℕ, n ≤ 16 → ∃ t, paid C hr x (path u w n) t ∧ t.1 = s.1) ∧
  (∀ n : ℕ, n ≤ 12 → fourBits C x (path u w (n+4)) (path u w n)) ∧
  ¬ fourBits C x (path u w 2) (path u w 0)

def physical (F : Receiver) := wireAt (Wire336.draw F)

end Seeker.Audit236
