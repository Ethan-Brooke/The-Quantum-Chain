/-
name: APFSeeker_S337_TheWaysHeldByEachRingOfTheThreeReceivers
title: The ways held by each ring of the three receivers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 337 of the packet 350 to 353 (251 sources), Closet seeker/337/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 337, each under the author's own name and, where there is one, the author's own comment: Price337.usage,
    Price337.comparison.
 Sources, in order: Price337.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S336_ThreeReceiversWithOneAnswerAndDifferentSpareSigns
import Definitions.Def_APFSeeker_S321_TheFourReferencesTheCancellationPanelAndTheAnswersOfOneHeldPair
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Seeker.Actual335
end Seeker.Actual335
namespace Seeker.Answer336
end Seeker.Answer336
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Count337
end Seeker.Count337
namespace Seeker.Extra336
end Seeker.Extra336
namespace Seeker.Least337
end Seeker.Least337
namespace Seeker.Cancel321
end Seeker.Cancel321
namespace Seeker.Duty321
end Seeker.Duty321
namespace Seeker.Effects321
end Seeker.Effects321
namespace Seeker.Other319
end Seeker.Other319
namespace Seeker.Pack320
end Seeker.Pack320
namespace Seeker.Serial319
end Seeker.Serial319
namespace Seeker.Trial320
end Seeker.Trial320
namespace Seeker.Whole335
end Seeker.Whole335

namespace Seeker.Price337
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
open Count337 Least337 Whole335 Actual335 Contact326 Answer336 Extra336

/-- Record 106 arithmetic on a held family, separate from bill86. -/
def usage (ε : NNReal) (g : FamilyN 2) : NNReal :=
  ε * ((∑ u, tallyN g u).toNat : NNReal)

def comparison (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  Result336.comparison C hr x w s ∧
  (∀ (a : Pattern) (u v : Pattern → Signs),
    let r := rooms s u a
    let t := rooms s v a
    paid C hr x (words w u a) r ∧
    (∀ i, held (context89 r.2 i)) ∧
    (∀ i, ∑ ab : Bool × Bool, tallyN (family89 r.2) (i,ab) = 1) ∧
    (∀ D : APFOne.Dist gTwo, D.val r = D.val t) ∧
    numN (tallyN (family89 r.2)) 1 = numN (tallyN (family89 t.2)) 1 ∧
    (∀ ε : NNReal,
      bill86 ε (words w u a) = 3 * ε ∧
      usage ε (family89 r.2) = 2 * ε ∧
      ∀ g : FamilyN 2, numN (tallyN g) 1 = numN (tallyN (family89 t.2)) 1 →
        usage ε (family89 r.2) ≤ usage ε g)) ∧
  ∀ k : Signs, ∃ a : Pattern,
    patternOf (rooms s clear a) = (base,k) ∧
    patternOf (rooms s extra a) = ((true,false),k) ∧
    ¬ remaining C x (words w clear a) ⟨gTwo,Branch336.probe⟩ ∧
    remaining C x (words w extra a) ⟨gTwo,Branch336.probe⟩ ∧
    paid C hr x ((words w extra a).append Branch336.probe) (rooms s extra a)

end Seeker.Price337
