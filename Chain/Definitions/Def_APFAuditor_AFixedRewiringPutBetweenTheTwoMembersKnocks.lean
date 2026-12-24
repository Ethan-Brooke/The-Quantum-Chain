/-
name: APFAuditor_AFixedRewiringPutBetweenTheTwoMembersKnocks
title: A fixed rewiring put between the two members' knocks
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 fromOne: one output comes from one ring. common, routing: both rings knocked, and a reversible change that respects it and is wired so. advance: so many knocks. crosses: the first ring reaches the second. mid: the first's knocks, the
 change, and the second's.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheThreeFormsOfTheTestTogetherWithTheControls
import Theorems.Thm_APFAuditor_on_both_original_launches_the_three_forms_of_the_test_agree_every_receiver_gives_one_service_at_one_price_and_the_controls_fall_where_they_should

set_option autoImplicit false

namespace Seeker.Audit237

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

open Audit236

variable {u : Offer} {F : Receiver}

open Seeker.Fifth321 (oldBit)

/-- One observable bit from each output ring has a single source ring.
    This is weaker than a signed permutation of the four outputs. -/
def fromOne (g : Pattern → Signs) : Prop :=
  (∀ z : Pattern, (g z).1 = (g (z.1,z.1)).1) ∨
  (∀ z : Pattern, (g z).1 = (g (z.2,z.2)).1)

def common (a : Pattern) : Pattern := (spin a.1,spin a.2)

def routing (H : Receiver) : Prop :=
  Function.Injective H ∧ (∀ a, H (common a) = common (H a)) ∧
  fromOne (fun a => (H a).1) ∧ fromOne (fun a => (H a).2)

def advance (a z : Signs) := spin^[Six335.count a] z

def crosses (H : Receiver) : Prop := (H (Cycle326.one,base)).2 ≠ (H rest).2

/-- A first block on 0, one intermediate operation, then a second block on 1. -/
def mid (H : Receiver) (a : Pattern) : Pattern :=
  ((H (a.1,base)).1,advance a.2 (H (a.1,base)).2)

end Seeker.Audit237
