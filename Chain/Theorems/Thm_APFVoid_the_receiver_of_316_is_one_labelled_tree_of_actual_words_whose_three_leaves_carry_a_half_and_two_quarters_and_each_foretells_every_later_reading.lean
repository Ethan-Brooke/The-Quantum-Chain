/-
name: APFVoid_the_receiver_of_316_is_one_labelled_tree_of_actual_words_whose_three_leaves_carry_a_half_and_two_quarters_and_each_foretells_every_later_reading
title: The receiver of 316 is one labelled tree of actual words whose three leaves carry a half and two quarters, and each foretells every later reading
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. effects, weights_at_B: the three effects are those of the installed list, a half, a quarter and a quarter.
 2. supported_at_B: as the installed interface for a measurement with its words.
 3. later_reading: at each leaf the tree foretells every later reading of the room reached.
 4. occupant_measurement, launched: as a measurement of Paper 5, and on both named launches.
note: The shares come from the settings. "Chance" in the names is a share computed from the settings, and no chance is claimed. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheReceiverOf316AsOneLabelledTreeOfTwoGuardedStages
import Theorems.Thm_APFVoid_on_316_a_guarded_copy_ends_in_the_same_whole_room_as_the_plain_one_and_each_of_the_three_leaves_is_reached_by_a_paid_word_with_the_coarse_reading_after_it
import Theorems.Thm_APFSeeker_one_ending_kept_and_two_merged_by_a_fixed_exchange_and_copy_on_one_paid_history_with_every_later_answer_of_the_kept_one_the_same
import Definitions.Def_APFVoid_TheReceiverOf316AsTwoStagesAndTheEndsOfItsThreeLeaves
import Definitions.Def_APFSeeker_S316_ThreeEndingsOfAFixedFamilyAndTheExchangeAndCopyThatMergesTwoOfThem

set_option autoImplicit false

namespace Astra.Instrument316

open Matrix APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open APFSib.TheFarEndAtTheEnds APFSib.TheFarEndOnTallies APFSib.K2Readout

open APFSib.Fragment APFSib.Measure Astra.RecordRefinement316 Astra.Apparatus316

theorem sum_stage (s z : Room) (m : Bool) (f : Fin (stage s z m).n → Mx 2) :
    ∑ j, f j = f ⟨0,by cases m <;> exact Nat.zero_lt_succ 1⟩ +
      f ⟨1,by cases m <;> exact Nat.lt_succ_self 1⟩ := by
  cases m <;> exact Fin.sum_univ_two f

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- The labelled tree itself computes each effect of the existing normalized occupant list. -/
theorem effects (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (z : Room) (i : Fin 3) : leafEffect s z i = threeWay s (1/2) i := by
  have d := branch_data hc p l r
  have h := d.2.2.2
  have a := rayData (received s)
  have b := rayData (received (after 0 s))
  fin_cases i <;> simp only [leafEffect,instrument,yesAt,eff,sum_stage] <;>
    norm_num [stage,binary,yesAt,eff,sum_stage,Fin.sum_univ_two,threeWay,
      a.1,a.2.1,b.1,b.2.1,(screen_proj s).1,(screen_proj (after 0 s)).1,
      (screen_proj (after 0 s)).2,h.1,h.2]
  all_goals dsimp only [stage,binary,eff]
  all_goals simp [stop_yes,stop_no,a.1,a.2.1,b.1,b.2.1,(screen_proj s).1,(screen_proj (after 0 s)).1,
    (screen_proj (after 0 s)).2,h.1,h.2]
  all_goals norm_num [screen]

theorem weights_at_B (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Fin 3) :
    chance (receiver s) (leafEffect s (receiver s) i) = ![(1/2 : ℝ),1/4,1/4] i := by
  rw [effects hc p l r]
  obtain ⟨_,h,j,k,_⟩ := balanced (receiver s) s (branch_data hc p l r).1 (1/2)
  fin_cases i <;> assumption

/-- On each branch the instrument update predicts every valid later reading of its actual room. -/
theorem later_reading (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (i : Fin 3) (F : Room → Mx 2) (validF : ∀ z, valid (F z)) :
    laterEffect i F (instrument s (receiver s)) =
      chance (finish s (label i)) (F (finish s (label i))) • leafEffect s (receiver s) i := by
  let t := after 0 s
  let b := receiver s
  let d := rightRoom s
  have pb := (controls hc (turnPaid p 0) 3 1).2.2.1
  obtain ⟨ha,_,_,pd⟩ := identicalTests hc p l r
  obtain ⟨_,ht,hot,hQ,hL⟩ := branch_data hc p l r
  have axis (u : Room) {y : Room} {v : Offer} (q : paid C hr y v u) :
      screen (opposite u) = ray (received u) := by rw [oppositeEffect q,screen,sub_sub_cancel]
  have a := (conditionalRead hc pb (show alignedAt 0 s from l.trans r.symm) (axis s p)
    (by rw [ha]; norm_num) (validF (landed (opposite s) 0 b))).2.1
  have one := (conditionalRead hc pd (reference p (l.trans r.symm) 1).2
    (axis t (turnPaid p 0)) (by rw [hot]; norm_num)
    (validF (landed (opposite t) 1 d))).2.1
  have three := (conditionalRead hc pd (reference p (l.trans r.symm) 3).2
    (target (turnPaid p 0)).symm (by rw [ht]; norm_num)
    (validF (landed t 3 d))).2.1
  rw [axis s p] at a
  rw [axis t (turnPaid p 0)] at one
  rw [← same_endpoint s i,effects hc p l r]
  have hhalf : (1 - 1/2 : ℝ) = 1/2 := by norm_num
  dsimp only [t,d,b] at one three a
  fin_cases i <;> simp only [instrument,laterEffect,sum_stage] <;>
    norm_num [stage,binary,laterEffect,sum_stage,Fin.sum_univ_two,endpoint,threeWay,
      (rayData (received s)).1,(rayData (received t)).1,(screen_proj s).1,
      (screen_proj t).1,a,one,three,mul_smul_comm,smul_mul_assoc,hL,hQ,hhalf]
  all_goals dsimp only [stage,binary]
  all_goals simp [(rayData (received s)).1,(rayData (received (after 0 s))).1,
    (screen_proj s).1,(screen_proj (after 0 s)).1,a,one,three,hL,hQ]
  all_goals norm_num [screen]

/-- Paper 5's occupant measurement and the old binary measurement read the tree's actual effects. -/
theorem occupant_measurement (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let b := receiver s
    (∃ (m : OccMs 2) (h : m.1 = 3), ∀ i : Fin 3,
      (m.2.1 (Fin.cast h.symm i)).1 = leafEffect s b i ∧
      (occupantFragment 2).weight (received b) (m.2.1 (Fin.cast h.symm i)) =
        ![(1/2 : ℝ),1/4,1/4] i) ∧
    two s 0 = leafEffect s b 0 ∧ two s 1 = leafEffect s b 1 + leafEffect s b 2 := by
  intro b
  obtain ⟨_,⟨m,h,entry⟩,unchanged,split⟩ := lists s (a := 1/2) (by norm_num) (by norm_num)
  refine ⟨⟨m,h,fun i => ?_⟩,?_,?_⟩
  · have same := (entry i).trans (effects hc p l r b i).symm
    exact ⟨same,(Seeker.Odds313.identifies b _).trans
      ((congrArg (chance b) same).trans (weights_at_B hc p l r i))⟩
  · rw [effects hc p l r]
    exact unchanged
  · rw [effects hc p l r,effects hc p l r]
    exact split

/-- Supply the existing supported-measurement interface with the same words and tree effects. -/
theorem supported_at_B (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    supported C x (afterB w s) (receiver s) (word s) (leafEffect s (receiver s)) := by
  obtain ⟨⟨m,h,entry⟩,_,_⟩ := occupant_measurement hc p l r
  refine ⟨⟨m,h,fun i => (entry i).1⟩,fun i => ?_⟩
  have admitted := (paid_leaf hc p l r i).2.1
  rw [weights_at_B hc p l r]
  exact iff_of_true admitted (by fin_cases i <;> norm_num)

/-- Instantiate the connection at both original named service launches. -/
theorem launched (C : NNReal) (hc : 1 ≤ C) (side : Bool) :
    let hr := respects hc
    let x := APFOne.FirstPairRecord.start APFOne.TicksBeforePair.site side Seeker.Pair083.named83
    ∃ (extra : Offer) (s : Room),
      let w := Seeker.Domain089.serveThenSettle89.append extra
      ∀ i : Fin 3, paid C hr x ((afterB w s).append (word s i)) (finish s (label i)) ∧
        chance (receiver s) (leafEffect s (receiver s) i) = ![(1/2 : ℝ),1/4,1/4] i := by
  intro hr x
  obtain ⟨_,_,_,_,_,_,_,_,_,extra,s,p,_,l,r,_⟩ := Seeker.Certain316.named C hc side
  exact ⟨extra,s,fun i => ⟨same_endpoint s i ▸ paid_leaf hc p l r i,weights_at_B hc p l r i⟩⟩

end Astra.Instrument316
