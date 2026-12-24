/-
name: APFVoid_on_316_a_guarded_copy_ends_in_the_same_whole_room_as_the_plain_one_and_each_of_the_three_leaves_is_reached_by_a_paid_word_with_the_coarse_reading_after_it
title: On 316 a guarded copy ends in the same whole room as the plain one, and each of the three leaves is reached by a paid word with the coarse reading after it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. guarded_reset, same_endpoint: the cells that the guard writes are written over by the copy, so the ends are the installed ones.
 2. paid_leaf, readout: each leaf is reached by a paid word, and the coarse reading follows on it.
 3. screen_proj, stop_yes, stop_no, branch_data: lemmas for the file after it.
note: Shares are not spoken of here. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheReceiverOf316AsTwoStagesAndTheEndsOfItsThreeLeaves
import Theorems.Thm_APFSeeker_one_ending_kept_and_two_merged_by_a_fixed_exchange_and_copy_on_one_paid_history_with_every_later_answer_of_the_kept_one_the_same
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

theorem screen_proj (a : Room) :
    (screen a)ᴴ = screen a ∧ screen a * screen a = screen a := by
  obtain ⟨herm,idem,_⟩ := rayData (received a)
  unfold screen
  exact ⟨by rw [conjTranspose_sub,conjTranspose_one,herm],
    by rw [sub_mul,one_mul,mul_sub,mul_one,idem,sub_self,sub_zero]⟩

theorem stop_yes {A : Room → Type} {sem : ∀ z, A z → Inst Room} (z : Room) :
    eff (Tree.yes (A := A) (sem := sem) z) = 1 := rfl

theorem stop_no {A : Room → Type} {sem : ∀ z, A z → Inst Room} (z : Room) :
    eff (Tree.no (A := A) (sem := sem) z) = 0 := rfl

/-- The guard writes cells subsequently overwritten by the copy. Equality is of complete rooms. -/
theorem guarded_reset (a z : Room) (n : ℕ) : landed a n z = resetTo n z := by
  unfold landed
  induction n with
  | zero =>
    refine Prod.ext ?_ ?_
    · rfl
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    fin_cases j <;> rfl
  | succ n ih => exact congrArg (after 0) ih

theorem same_endpoint (s : Room) (i : Fin 3) :
    endpoint s (receiver s) i = finish s (label i) := by
  fin_cases i
  · rfl
  · exact guarded_reset _ _ 1
  · exact guarded_reset _ _ 3

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

theorem branch_data (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    let d := rightRoom s
    chance (receiver s) (screen s) = 1/2 ∧
    chance d (screen t) = 1/2 ∧ chance d (screen (opposite t)) = 1/2 ∧
    screen s * screen t * screen s = (1/2 : ℝ) • screen s ∧
    screen s * ray (received t) * screen s = (1/2 : ℝ) • screen s := by
  intro t d
  have pb := (controls hc (turnPaid p 0) 3 1).2.2.1
  have half := (distinguish hc p l r).2.2.2.2.2.1
  have pos : 0 < chance (receiver s) (screen s) := by rw [half]; norm_num
  have base : chance (opposite s) (screen t) = 1/2 := by
    rw [symmetric,otherWeight p,symmetric t s,(signature hc p l r).1]
    norm_num
  have output := (reference p (l.trans r.symm) 2).2
  have data := conditionalRead hc pb output (target p).symm pos
    (flipValid (rayData (received t)).2.2.1)
  have hd : chance d (screen t) = 1/2 := data.1.trans base
  have ht := turnPaid p 0
  have ho : chance d (screen (opposite t)) = 1/2 := by rw [otherWeight ht,hd]; norm_num
  have complement : screen (opposite t) = ray (received t) := by
    rw [oppositeEffect ht,screen,sub_sub_cancel]
  have aux := (conditionalRead hc pb output (target p).symm pos
    (rayData (received t)).2.2.1).2.1
  rw [complement] at ho
  exact ⟨half,hd,complement ▸ ho,data.2.1.trans (congrArg (· • screen s) hd),
    aux.trans (congrArg (· • screen s) ho)⟩

theorem paid_leaf (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Fin 3) :
    paid C hr x ((afterB w s).append (word s i)) (endpoint s (receiver s) i) := by
  obtain ⟨_,_,pa,pd⟩ := identicalTests hc p l r
  obtain ⟨_,right,left,_⟩ := branch_data hc p l r
  fin_cases i
  · exact pa
  · have go : 0 < chance (rightRoom s) (screen (opposite (after 0 s))) := by rw [left]; norm_num
    change paid C hr x ((afterB w s).append ((rightNext s).append (leftFirst s))) _
    rw [← Word.append_assoc]
    exact (stagePaid hc pd _ 1 go).1
  · have go : 0 < chance (rightRoom s) (screen (after 0 s)) := by rw [right]; norm_num
    change paid C hr x ((afterB w s).append ((rightNext s).append (rightFirst s))) _
    rw [← Word.append_assoc]
    exact (stagePaid hc pd _ 3 go).1

/-- Carry each reached record and every charged continuation into the existing coarse reader. -/
theorem readout (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Fin 3) :
    let v := (afterB w s).append (word s i)
    let h := history (afterB w s) s (label i)
    remaining C x v = remaining C x h ∧
    (∀ j, remaining C x v ⟨gTwo,outcomeWord s j⟩ ↔ label i = j) ∧
    paid C hr x (v.append coarseWord) (coarseRoom (finish s (label i))) ∧
    (remaining C x (v.append coarseWord) ⟨gTwo,cellTest90 17⟩ ↔ label i = .kept) ∧
    (remaining C x (v.append coarseWord) ⟨gTwo,cellTest90 12⟩ ↔ label i ≠ .kept) := by
  intro v h
  have q := paid_leaf hc p l r i
  rw [same_endpoint] at q
  have eq := samePaid q (readings hc p l r _).1 rfl
  have later := common_suffix eq coarseWord
  exact ⟨eq,fun j => (Iff.of_eq (congrFun eq _)).trans (incidence hc p l r _ j),
    coarsePaid q,(Iff.of_eq (congrFun later _)).trans (protected_pointer hc p l r _).2,
    (Iff.of_eq (congrFun later _)).trans (alternative_pointer hc p l r _).2⟩

end Astra.Instrument316
