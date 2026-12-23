/-
name: APFVoid_the_receiver_of_316_beside_a_partners_two_ring_question_gives_the_four_joint_entries_in_either_order_and_each_side_summed_leaves_the_other_as_it_was
title: The receiver of 316 beside a partner's two-ring question gives the four joint entries in either order, and each side summed leaves the other as it was
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. flat_calibration, paid_turn, phase_bins: with one paid knock for the port, the three leaves group into the two phase entries.
 2. joint_effects, joint_marginal, unread, coordinate_marginal: beside a partner's question, in either order: the four entries; and the sum over one side's answers is the other's question alone.
 3. sib_outcomes: these are the two forms Sib's row asks. met_crossed, four_on_prepared_joint, six_on_prepared_joint: on the crossed pair the entries are nought and a half.
 4. run_fine_eq, run_four_eq, run_unread, fine_halves, run_coordinate_marginal: the same, followed branch by branch on the two trees. named_receiver: from both named launches.
note: The pair of the two is a represented joint. That two occupants hold it is not shown. "Chance" in the names is a share computed from the settings, and no chance is claimed. P10 is not derived and stays counted, once. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheReceiversLeavesBesideAPartnersTwoRingQuestionInEitherOrder
import Theorems.Thm_APFVoid_on_316_a_guarded_copy_ends_in_the_same_whole_room_as_the_plain_one_and_each_of_the_three_leaves_is_reached_by_a_paid_word_with_the_coarse_reading_after_it
import Theorems.Thm_APFVoid_the_receiver_of_316_is_one_labelled_tree_of_actual_words_whose_three_leaves_carry_a_half_and_two_quarters_and_each_foretells_every_later_reading
import Definitions.Def_APFVoid_TheReceiverOf316AsTwoStagesAndTheEndsOfItsThreeLeaves
import Definitions.Def_APFVoid_TheReceiverOf316AsOneLabelledTreeOfTwoGuardedStages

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

private theorem component_value (z : Signs) :
    GaussianInt.toComplex (component z) =
      (APFMark.Inside.signZ z.1 : ℂ) + (APFMark.Inside.signZ z.2 : ℂ) * I := by
  apply Complex.ext <;> simp [GaussianInt.re_toComplex,GaussianInt.im_toComplex,component]

theorem flat_calibration (s : Room)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    unitPair s = flat := by
  funext j
  fin_cases j <;> rw [element,component_value] <;>
    simp [l,r,flat,c,APFMark.Inside.signZ]

/-- The phase calibration on the input port is a native, paid, far-ring quarter turn. -/
theorem paid_turn (p : paid C hr x w s) :
    paid C hr x (w.append (nativeWord 1)) (after 1 s) ∧
    unitPair (after 1 s) = sQ *ᵥ unitPair s := by
  refine ⟨turnPaid p 1,?_⟩
  funext j
  fin_cases j
  · change unitPair (after 1 s) 0 = (sQ *ᵥ unitPair s) 0
    rw [sQ,mulVec_diagonal,element,signOther s 1 0 (by decide),← element]
    simp
  · change unitPair (after 1 s) 1 = (sQ *ᵥ unitPair s) 1
    rw [sQ,mulVec_diagonal,element,signTurn s p.2.2.1.2.2,element,component_value,component_value]
    obtain ⟨u,v⟩ := signAt s 1
    cases u <;> cases v <;> norm_num [spin,APFMark.Inside.signZ] <;> ring_nf <;>
      rw [Complex.I_sq] <;> ring

private theorem unitary_turn : sQᴴ * sQ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sQ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal,Matrix.one_apply]

private theorem flat_phase : sQᴴ * vecMulVec flat (star flat) * sQ = Pph := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sQ,flat,c,Pph,vecMulVec,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal,
      Complex.ext_iff,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im]

theorem phase_bins (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (a : Fin 2) :
    group (turned s) a = Pout a := by
  obtain ⟨_,kept,split⟩ := occupant_measurement hc p l r
  have flatRay : ray (received s) = vecMulVec flat (star flat) := by
    change vecMulVec (unitPair s) (star (unitPair s)) = _
    rw [flat_calibration s l r]
  have pos : sQᴴ * ray (received s) * sQ = Pph := by rw [flatRay,flat_phase]
  have outside : sQᴴ * screen s * sQ = 1 - Pph := by
    rw [screen,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,unitary_turn,pos]
  fin_cases a
  · change sQᴴ * leafEffect s (receiver s) 0 * sQ = Pph
    rw [← kept]
    change sQᴴ * (1 - (1-ray (received s))) * sQ = Pph
    rw [sub_sub_cancel,pos]
  · change sQᴴ * leafEffect s (receiver s) 1 * sQ + sQᴴ * leafEffect s (receiver s) 2 * sQ = 1 - Pph
    rw [← Matrix.add_mul,← Matrix.mul_add,← split]
    exact outside

theorem joint_effects (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (o : Order) (a b : Fin 2) : four o s a b = beside o (Pout a) (Qsel b) := by
  rw [← phase_bins hc p l r a]
  cases o <;> fin_cases a <;> simp [four,fine,group,beside,add_kronecker,kronecker_add]

/-- Summing the recorded phase, on either member, returns the original partner effect. -/
theorem joint_marginal (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (o : Order) (b : Fin 2) :
    four o s 0 b + four o s 1 b = beside o 1 (Qsel b) := by
  rw [joint_effects hc p l r,joint_effects hc p l r]
  cases o
  · change Pph ⊗ₖ Qsel b + (1-Pph) ⊗ₖ Qsel b = _
    rw [← add_kronecker,add_sub_cancel]
    rfl
  · change Qsel b ⊗ₖ Pph + Qsel b ⊗ₖ (1-Pph) = _
    rw [← kronecker_add,add_sub_cancel]
    rfl

/-- Compare the recorded split directly with a local unread hold on arbitrary joint data. -/
theorem unread (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (o : Order) (Us : Mx 2) (hu : Usᴴ * Us = 1) (b : Fin 2) (v : J → ℂ) :
    jread v (four o s 0 b) + jread v (four o s 1 b) =
      jread (beside o Us 1 *ᵥ v) (beside o 1 (Qsel b)) := by
  have h : jread v (four o s 0 b) + jread v (four o s 1 b) =
      jread v (beside o 1 (Qsel b)) := by
    rw [← joint_marginal hc p l r]
    simp only [jread,add_mulVec,dotProduct_add]
  rw [h,turning_a_joint_moves_the_reading]
  cases o <;> simp only [beside,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,hu]

/-- Feed the actual four bins to Sib's two premises interfaces, with the recorded phase index in its proper slot. -/
theorem sib_outcomes (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    PhaseThenCoordinate (four .phaseFirst s) ∧
    CoordinateThenPhase (fun b a => four .phaseSecond s a b) := by
  have first : four .phaseFirst s = fun a b => Pout a ⊗ₖ Qsel b :=
    funext fun a => funext fun b => joint_effects hc p l r _ a b
  have second : (fun b a => four .phaseSecond s a b) = fun b a => Qsel b ⊗ₖ Pout a :=
    funext fun b => funext fun a => joint_effects hc p l r _ a b
  rw [first,second]
  exact ⟨the_products_meet_the_phase_then_coordinate_premises,
    the_products_meet_the_coordinate_then_phase_premises⟩

theorem met_crossed (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let v := qturn2 *ᵥ pair flat flat
    (jread v (yzOf (four .phaseFirst s)) +
      jread v (zyOf (fun b a => four .phaseSecond s a b))).re = 2 := by
  intro v
  dsimp only [v]
  rw [the_held_meeting_takes_two_flat_members_to_the_met_joint]
  exact so_the_met_joint_reads_crossed_two_on_outcomes_fixed_natively _ _
    (sib_outcomes hc p l r).1 (sib_outcomes hc p l r).2

private theorem coord_sum (f : Fin (coordinateSem 0 ()).n → Mx 2) :
    ∑ j, f j = f (0 : Fin 2) + f (1 : Fin 2) := Fin.sum_univ_two f

theorem coordinate_effect (b : Fin 2) : eff (yesAt b coordinate) = Qsel b := by
  fin_cases b <;> simp only [coordinate,yesAt,eff,coord_sum]
  · change Q0ᴴ * 1 * Q0 + Q1ᴴ * 0 * Q1 = Q0
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q0,Matrix.mul_apply,Fin.sum_univ_two]
  · change Q0ᴴ * 0 * Q0 + Q1ᴴ * 1 * Q1 = Q1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q1,Matrix.mul_apply,Fin.sum_univ_two]

/-- The held meeting itself supplies the joint used to test the four bins. -/
private theorem met_table (o : Order) (a b : Fin 2) :
    jread met (beside o (Pout a) (Qsel b)) = if a = b then 0 else 1/2 := by
  cases o <;> fin_cases a <;> fin_cases b <;>
    norm_num [beside,Pout,Pph,Qsel,Q0,Q1,jread,met,c,Matrix.mulVec,dotProduct,
      Fintype.sum_prod_type,Fin.sum_univ_two,kroneckerMap_apply,Matrix.one_apply,
      Complex.ext_iff,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  all_goals norm_num [map_ofNat,Complex.div_ofNat_re,Complex.div_ofNat_im]

theorem four_on_prepared_joint (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (o : Order) (a b : Fin 2) :
    jread (qturn2 *ᵥ pair flat flat) (four o s a b) = if a = b then 0 else 1/2 := by
  rw [the_held_meeting_takes_two_flat_members_to_the_met_joint,joint_effects hc p l r,met_table]

/-- Evaluate the two original trees branch by branch before any labels are combined. -/
theorem run_fine_eq (o : Order) (s : Room) (i : Fin 3) (b : Fin 2) (v : J → ℂ) :
    runFine o s i b v = (jread v (fine o s i b)).re := by
  cases o <;> rw [runFine,weight12_eq,coordinate_effect]
  · change (jread (beside .phaseFirst sQ 1 *ᵥ v) (leafEffect s (receiver s) i ⊗ₖ Qsel b)).re = _
    rw [turning_a_joint_moves_the_reading]
    simp only [fine,beside,turned,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
  · change (jread (beside .phaseSecond sQ 1 *ᵥ v) (Qsel b ⊗ₖ leafEffect s (receiver s) i)).re = _
    rw [turning_a_joint_moves_the_reading]
    simp only [fine,beside,turned,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]

theorem run_four_eq (o : Order) (s : Room) (a b : Fin 2) (v : J → ℂ) :
    group (fun i => runFine o s i b v) a = (jread v (four o s a b)).re := by
  fin_cases a <;> simp [group,four,run_fine_eq,jread,add_mulVec,dotProduct_add]

theorem run_unread (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (o : Order) (b : Fin 2) (v : J → ℂ) :
    let scores := fun a => group (fun i => runFine o s i b v) a
    scores 0 + scores 1 = (jread (beside o sQ 1 *ᵥ v) (beside o 1 (Qsel b))).re := by
  intro scores
  dsimp only [scores]
  rw [run_four_eq,run_four_eq,← Complex.add_re,unread hc p l r o sQ unitary_turn]

theorem fine_halves (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (o : Order)
    (v : J → ℂ) (b : Fin 2) : runFine o s 1 b v = runFine o s 2 b v := by
  have eq : leafEffect s (receiver s) 1 = leafEffect s (receiver s) 2 := by
    rw [effects hc p l r,effects hc p l r]
    change (1/2 : ℝ) • screen s = (1-1/2 : ℝ) • screen s
    norm_num
  simp only [run_fine_eq,fine,turned,eq]

/-- All six weights of the evaluated receiver on the actual held preparation. -/
theorem six_on_prepared_joint (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (o : Order) (i : Fin 3) (b : Fin 2) :
    runFine o s i b (qturn2 *ᵥ pair flat flat) = (![![(0:ℝ),1/2],![1/4,0],![1/4,0]] i b) := by
  let v := qturn2 *ᵥ pair flat flat
  have table (a : Fin 2) : group (fun k => runFine o s k b v) a = (if a = b then (0:ℝ) else 1/2) := by
    rw [run_four_eq,four_on_prepared_joint hc p l r]
    split <;> norm_num
  have kept := table 0
  have alt := table 1
  have same := fine_halves hc p l r o v b
  change runFine o s i b v = _
  fin_cases b <;> fin_cases i <;> norm_num [group] at kept alt same ⊢ <;>
    first | exact kept
          | (change runFine o s (1 : Fin 3) _ v = _; linarith only [alt,same])
          | (change runFine o s (2 : Fin 3) _ v = _; linarith only [alt,same])

/-- Both named launches supply the local paid histories whose labelled tree feeds the joint read. -/
theorem named_receiver (C : NNReal) (hc : 1 ≤ C) (side : Bool) :
    let hr := respects hc
    let x := APFOne.FirstPairRecord.start APFOne.TicksBeforePair.site side Seeker.Pair083.named83
    ∃ (extra : Offer) (s : Room),
      let w := Seeker.Domain089.serveThenSettle89.append extra
      (∀ i : Fin 3, paid C hr x ((Astra.RecordRefinement316.afterB w s).append (word s i))
        (endpoint s (receiver s) i)) ∧
      ∀ (o : Order) (i : Fin 3) (b : Fin 2), runFine o s i b (qturn2 *ᵥ pair flat flat) =
        (![![(0:ℝ),1/2],![1/4,0],![1/4,0]] i b) := by
  intro hr x
  obtain ⟨_,_,_,_,_,_,_,_,_,extra,s,p,_,l,r,_⟩ := Seeker.Certain316.named C hc side
  exact ⟨extra,s,paid_leaf hc p l r,six_on_prepared_joint hc p l r⟩

/-- Suppressing the coordinate label in the same four-bin report retains the receiver phase. -/
theorem coordinate_marginal (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (o : Order) (a : Fin 2) :
    four o s a 0 + four o s a 1 = beside o (Pout a) 1 := by
  have total : Qsel 0 + Qsel 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Qsel,Q0,Q1,Matrix.one_apply]
  rw [joint_effects hc p l r,joint_effects hc p l r]
  cases o <;> simp only [beside,← add_kronecker,← kronecker_add,total]

theorem run_coordinate_marginal (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (o : Order) (a : Fin 2) (v : J → ℂ) :
    let scores := fun b => group (fun i => runFine o s i b v) a
    scores 0 + scores 1 = (jread v (beside o (Pout a) 1)).re := by
  intro scores
  dsimp only [scores]
  rw [run_four_eq,run_four_eq,← coordinate_marginal hc p l r]
  simp only [jread,add_mulVec,dotProduct_add,Complex.add_re]

end Astra.JointReceiver316
