/-
name: APFVoid_two_profiles_paired_without_a_meeting_give_a_quarter_in_every_joint_entry
title: Two profiles paired without a meeting give a quarter in every joint entry
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 oneKnockControl: one source knocked once and one left flat, set side by side: each of the four entries is a quarter, and not nought and a half.
note: The control beside the row on the joint receiver. "Chance" in the names is a share computed from the settings, and no chance is claimed. P10 is not derived and stays counted, once. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_the_receiver_of_316_beside_a_partners_two_ring_question_gives_the_four_joint_entries_in_either_order_and_each_side_summed_leaves_the_other_as_it_was
import Definitions.Def_APFVoid_TheReceiversLeavesBesideAPartnersTwoRingQuestionInEitherOrder

set_option autoImplicit false

namespace Astra.CrossedReference316

open Matrix Complex APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315

open APFSib.SumsOfPairs APFSib.HeldMeeting APFSib.NativeTests APFSib.NativeJointTests

open APFSib.HoldWorld APFSib.TheFarEndAtTheEnds APFSib.K2Readout

open Astra.JointReceiver316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- Keep the two source profiles as they are before a meeting. The first
    receives one native far-ring knock, and the second stays flat. Pairing
    them here is the represented control, not a joint preparation word. -/
theorem oneKnockControl (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (o : Order) (a b : Fin 2) :
    let v := pair (unitPair (after 1 s)) (unitPair s)
    jread v (four o s a b) =
      match o with
      | .phaseFirst => if a = 0 then 0 else 1/2
      | .phaseSecond => 1/4 := by
  intro v
  dsimp only [v]
  rw [joint_effects hc p l r,(paid_turn p).2,flat_calibration s l r]
  cases o <;> fin_cases a <;> fin_cases b <;>
    norm_num [pair, beside, Pout, Pph, Qsel, Q0, Q1, jread, sQ, flat, c,
      Matrix.diagonal, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, kroneckerMap_apply, Matrix.one_apply, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  all_goals norm_num [map_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]

end Astra.CrossedReference316
