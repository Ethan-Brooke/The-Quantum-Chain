/-
name: APFAuditor_two_inputs_with_one_product_are_two_with_one_sum_and_any_finite_part_of_a_faithful_row_can_be_renamed_to_the_second_ring_alone
title: Two inputs with one product are two with one sum, and any finite part of a faithful row can be renamed to the second ring alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. extend: a faithful table on four settings can be renamed by one reversible change so that it is the second ring's own.
 2. rightRow, viaPhase: the sum of a pair is its class.
 3. failsRelative: the receiver of the difference does not have the classes of the product.
note: A renaming is a reversible change of settings. Its bill is not spoken of here. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AReversibleRenamingOfSettingsTheRowWithTheFirstAtRestAndExactClasses
import Theorems.Thm_APFAuditor_four_positive_questions_at_each_cut_are_enough_to_see_whether_any_fixed_continuation_passes_the_one_series
import Definitions.Def_APFAuditor_FourPositiveQuestionsAtACutAndTheOneSeriesJudgedByThem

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

theorem extend (g : Signs → Pattern) (h : Function.Injective g) (s : Finset Signs) :
    ∃ p : Label, ∀ z ∈ s, p (g z) = (base,z) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert a t ha ih =>
    obtain ⟨p,k⟩ := ih
    refine ⟨p.trans (Equiv.swap (p (g a)) (base,a)),?_⟩
    intro z hz
    rw [Equiv.trans_apply]
    rcases Finset.mem_insert.mp hz with rfl | u
    · exact Equiv.swap_apply_left _ _
    · have ne : z ≠ a := fun e => ha (e ▸ u)
      have l : p (g z) ≠ p (g a) := fun e => ne (h (p.injective e))
      have r : p (g z) ≠ (base,a) := fun e => ne (congrArg Prod.snd ((k z u).symm.trans e))
      exact (Equiv.swap_apply_of_ne_of_ne l r).trans (k z u)

theorem rightRow (z : Signs) : phase (base,z) = z := by
  rcases z with ⟨i,j⟩
  cases i <;> cases j <;> rfl

theorem viaPhase (a b : Pattern) :
    phase a = phase b ↔ productReading (array a) = productReading (array b) :=
  Six335.exactly _ Six335.live a b

theorem reverseLabel : exactPairs backwards ∧ ¬ clocked backwards := by
  constructor
  · intro a b
    rw [← viaPhase]
    exact ⟨fun h => congrArg (fun z : Pattern => z.2.swap) h,
      fun e => congrArg (fun z : Signs => (base,z.swap)) e⟩
  · intro e
    exact e.2 (by decide)

theorem failsRelative : ¬ exactPairs opposite :=
  fun h => (by decide : opposite (Cycle326.one,base) ≠ opposite (base,Cycle326.one))
    ((h _ _).mpr (by decide))

end Seeker.Audit237
