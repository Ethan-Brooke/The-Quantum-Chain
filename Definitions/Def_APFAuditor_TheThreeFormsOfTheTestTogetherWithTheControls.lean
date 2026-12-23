/-
name: APFAuditor_TheThreeFormsOfTheTestTogetherWithTheControls
title: The three forms of the test together, with the controls
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 finding237: the statement of all of them on one paid cut.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AWordFromTheJointToTheTwoBlocksInARowAndAWordBack
import Definitions.Def_APFSeeker_S337_TheWaysHeldByEachRingOfTheThreeReceivers
import Theorems.Thm_APFAuditor_a_joint_has_the_classes_of_the_product_exactly_when_one_fixed_paid_word_leads_from_it_to_the_two_blocks_in_a_row_and_one_leads_back
import Theorems.Thm_APFSeeker_a_held_ring_holds_one_way_on_each_of_its_signs_so_a_spare_ring_put_back_to_its_first_sign_costs_as_much_as_one_that_remembers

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

def finding237 (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  (∀ a, ∃ y, paid C hr x (line w a) y ∧ y.1 = s.1 ∧ patternOf y = direct a) ∧
  (∀ u, ready C hr x s u →
    (exactPaid C x w u ↔ presents C hr x s w u ∧ returns C hr x s w u) ∧
    (exactPaid C x w u ↔ lineInterface C hr x s w u) ∧
    (exactPaid C x w u ↔ feedback C hr x s w u)) ∧
  (∀ F n, ∃ y, paid C hr x (path (physical F) w n) y ∧ y.1 = s.1 ∧ patternOf y = cut F n) ∧
  fourProbeTest C hr x w s (physical direct) ∧
  exactPaid C x w (physical backwards) ∧
  ¬ fourProbeTest C hr x w s (physical backwards) ∧
  feedback C hr x s w (physical backwards) ∧
  ¬ feedback C hr x s w (physical opposite) ∧
  ¬ feedback C hr x s w (physical extraBit) ∧
  ¬ feedback C hr x s w (physical blank)

end Seeker.Audit237
