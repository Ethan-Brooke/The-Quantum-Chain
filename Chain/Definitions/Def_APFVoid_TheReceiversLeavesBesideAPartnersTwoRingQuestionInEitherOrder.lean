/-
name: APFVoid_TheReceiversLeavesBesideAPartnersTwoRingQuestionInEitherOrder
title: The receiver's leaves beside a partner's two-ring question, in either order
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 turned, group: the three effects at the calibrated port, and the two entries. Order, beside, fine, four: one question beside another, in either order. coordinateSem, coordinate: the partner's question. runFine: both trees followed branch by
 branch.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_where_the_three_premises_come_from_positivity_needs_the_sums_coarse_graining_is_the_split_identity_with_a_hold_darkness_is_what_executes
import Theorems.Thm_APFSib_two_pairs_side_by_side_each_a_carrier_with_its_own_partner_have_a_composite_representation_with_a_unitary_isometry_whose_parts_meet_the_closure_reading
import Definitions.Def_APFVoid_TheReceiverOf316AsTwoStagesAndTheEndsOfItsThreeLeaves
import Definitions.Def_APFVoid_TheReceiverOf316AsOneLabelledTreeOfTwoGuardedStages
import Theorems.Thm_APFVoid_on_316_a_guarded_copy_ends_in_the_same_whole_room_as_the_plain_one_and_each_of_the_three_leaves_is_reached_by_a_paid_word_with_the_coarse_reading_after_it
import Theorems.Thm_APFVoid_the_receiver_of_316_is_one_labelled_tree_of_actual_words_whose_three_leaves_carry_a_half_and_two_quarters_and_each_foretells_every_later_reading

set_option autoImplicit false

namespace Astra.JointReceiver316

open Matrix Complex APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315

open APFSib.SumsOfPairs APFSib.HeldMeeting APFSib.HoldWorld APFSib.NativeTests APFSib.NativeJointTests

open APFSib.TheFarEndOnTallies APFSib.TheFarEndAtTheEnds APFSib.K2Readout

open APFSib.Fragment APFSib.Measure APFSib.TwoPairs Astra.Instrument316

open scoped Kronecker

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- The three local effects come from the measured receiver tree, expressed at the calibrated port. -/
noncomputable def turned (s : Room) (i : Fin 3) :=
  sQᴴ * leafEffect s (receiver s) i * sQ

def group {M : Type*} [Add M] (f : Fin 3 → M) (a : Fin 2) : M :=
  if a = 0 then f 0 else f 1 + f 2

inductive Order where
  | phaseFirst | phaseSecond
  deriving DecidableEq

noncomputable def beside (o : Order) (M N : Mx 2) : Matrix J J ℂ :=
  match o with
  | .phaseFirst => M ⊗ₖ N
  | .phaseSecond => N ⊗ₖ M

noncomputable def fine (o : Order) (s : Room) (i : Fin 3) (b : Fin 2) :=
  beside o (turned s i) (Qsel b)

/-- Both orders take phase as the first *label* and the partner's ring as the second label. -/
noncomputable def four (o : Order) (s : Room) (a b : Fin 2) :=
  group (fun i => fine o s i b) a

/-- A coordinate measurement in the partner's two-ring basis. The actual branch supplies its ring label. -/
noncomputable def coordinateSem (_ : Fin 2) (_ : Unit) : Inst (Fin 2) where
  n := 2
  K := Qsel
  next := id
  sum_one := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_two,Qsel,Q0,Q1,Matrix.mul_apply,Matrix.one_apply]

noncomputable def coordinate : LTree (fun _ : Fin 2 => Unit) coordinateSem 2 0 :=
  .step 0 () (fun j => .leaf _ (coordinateSem 0 () |>.next j))

/-- Run the original trees on the joint vector with Sib's recursive local-branch evaluator. -/
noncomputable def runFine (o : Order) (s : Room) (i : Fin 3) (b : Fin 2) (v : J → ℂ) : ℝ :=
  let t := yesAt i (instrument s (receiver s))
  let q := yesAt b coordinate
  match o with
  | .phaseFirst => weight12 q t (beside o sQ 1 *ᵥ v)
  | .phaseSecond => weight12 t q (beside o sQ 1 *ᵥ v)

end Astra.JointReceiver316
