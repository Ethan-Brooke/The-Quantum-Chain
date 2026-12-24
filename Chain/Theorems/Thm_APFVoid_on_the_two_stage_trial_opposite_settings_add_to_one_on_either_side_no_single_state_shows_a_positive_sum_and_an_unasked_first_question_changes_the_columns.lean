/-
name: APFVoid_on_the_two_stage_trial_opposite_settings_add_to_one_on_either_side_no_single_state_shows_a_positive_sum_and_an_unasked_first_question_changes_the_columns
title: On the two-stage trial opposite settings add to one on either side, no single state shows a positive sum, and an unasked first question changes the columns
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the two-sided comparisons of 20 December, Closet void/two-sided-additivity-310-315, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The readings here are the shares of the original two-stage trial of the Seeker's 312 to 315.
 1. complementary: a setting and its opposite add to one, on the side of the test and on the side of the preparation, and both preparations are reached.
 2. no_single_support_union, no_positive_combination, no_single_stage_sum: no single state allows all that two opposite states allow, or reads as a positive sum or mixture of them.
 3. physical_entry, repeat_table, crossed_table, sum_of_first_stages: the entries of the two-stage table are the actual readings, a half or nought on a repeat and a quarter each across, and the two first answers added give a half.
 4. marginal_test: with the same later question, leaving the first out and adding over its answers give different columns.
 5. original_labels, reached: the words are the original ones, and both launches reach the start.
note: "Chance" in the names is the Seeker's word for a share computed from the settings. No chance is claimed. To ask a question and lose its answer is not given a physical form here. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheFirstStageOfTheTwoStageTrialAndTheEntryOfTheTable

set_option autoImplicit false

namespace Astra.BoundaryAdditivity315

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233

open Seeker.Knock132 (after nativeWord)

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315

open Seeker.Reuse116 (remaining)

open APFSib.TheFarEndAtTheEnds APFSib.TheFarEndOnTallies APFSib.K2Readout

private theorem self_dark (s : Room) : chance s (screen s) = 0 :=
  (halved s _).symm.trans (compatible (received s)).2

private theorem bounded (u r : Room) :
    0 ≤ chance u (screen r) ∧ chance u (screen r) ≤ 1 := by
  rw [← halved]
  exact stateBounds (received u) (flipValid (rayData (received r)).2.2.1)

variable {C : NNReal} {hr : Respects C} {x s y u : Room} {w v : Offer}

/-- Complementary native reference settings add to one along either index
    of the represented detector table. Both preparations are reachable. -/
theorem complementary (p : paid C hr x w s) (r : Room) :
    paid C hr x ((w.append (nativeWord 0)).append (nativeWord 0)) (opposite s) ∧
    chance r (screen s) + chance r (screen (opposite s)) = 1 ∧
    chance s (screen r) + chance (opposite s) (screen r) = 1 := by
  have col : chance r (screen s) + chance r (screen (opposite s)) = 1 := by
    rw [otherWeight p]; ring
  refine ⟨turnPaid (turnPaid p 0) 0,col,?_⟩
  exact (congrArg₂ (· + ·) (symmetric s r) (symmetric (opposite s) r)).trans col

/-- Each candidate is compared with both constituents using the same original
    terminal word. Its self-screen blocks it and accepts at least one constituent. -/
theorem no_single_support_union (hc : 1 ≤ C) (p : paid C hr x w s) (q : paid C hr y v u) :
    let offer0 : WordFrom Fr gTwo := ⟨gTwo,stageWord u 0⟩
    ¬ remaining C y v offer0 ∧
    (remaining C x w offer0 ∨
      remaining C x ((w.append (nativeWord 0)).append (nativeWord 0)) offer0) := by
  intro offer0
  obtain ⟨opp,_,sum⟩ := complementary p u
  refine ⟨shuts hc q 0,?_⟩
  change remaining C x w ⟨gTwo,stageWord u 0⟩ ∨
    remaining C x ((w.append (nativeWord 0)).append (nativeWord 0)) ⟨gTwo,stageWord u 0⟩
  rw [stageIff hc p,stageIff hc opp]
  by_contra! h
  linarith

/-- Positive unnormalized sums and strictly interior normalized mixtures alike
    have no single-room representative for all these fixed screens. -/
theorem no_positive_combination (p : paid C hr x w s) (u : Room) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    chance u (screen u) < a * chance s (screen u) + b * chance (opposite s) (screen u) := by
  have h := (complementary p u).2.2
  have i := (bounded s u).1
  have j := (bounded (opposite s) u).1
  rw [self_dark]
  rcases eq_or_lt_of_le i with e | pos
  · have one : chance (opposite s) (screen u) = 1 := by linarith
    rw [← e,one,mul_zero,mul_one,zero_add]
    exact hb
  · exact add_pos_of_pos_of_nonneg (mul_pos ha pos) (mul_nonneg hb.le j)

-- false names the original A stage, true the original B stage.

theorem original_labels (s : Room) :
    firstWord s false = leftFirst s ∧ firstWord s true = rightFirst s ∧
    stageWord (opposite s) 0 = leftNext s ∧ stageWord s 2 = rightNext s :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem first_data (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Bool) :
    alignedAt (firstTurns i) (firstOutput s i) ∧
    screen (firstRef s i) = ray (received (firstOutput s i)) ∧
    chance s (screen (firstRef s i)) = 1/2 := by
  have h := (signature hc p l r).1
  have j := turnPaid p 0
  cases i
  · refine ⟨(reference p (l.trans r.symm) 1).2,?_,?_⟩
    · change screen (opposite (after 0 s)) = ray (received (after 0 s))
      rw [oppositeEffect j,screen,sub_sub_cancel]
    · change chance s (screen (opposite (after 0 s))) = 1/2
      rw [otherWeight j,h]; norm_num
  · exact ⟨(reference p (l.trans r.symm) 3).2,(target j).symm,h⟩

/-- The two-stage matrix entry coincides with the actual conditional reading.
    Whenever that entry is positive the entire sequence runs at the paid cut. -/
theorem physical_entry (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (i : Bool) (d : Room) (n : ℕ) :
    let k := w.append (firstWord s i)
    let z := landed (firstRef s i) (firstTurns i) s
    paid C hr x k z ∧
    chance z (screen d) = chance (firstOutput s i) (screen d) ∧
    branchScore s i d = (1/2) * chance z (screen d) ∧
    (remaining C x k ⟨gTwo,stageWord d n⟩ ↔ 0 < branchScore s i d) ∧
    (0 < branchScore s i d → paid C hr x (k.append (stageWord d n)) (landed d n z)) := by
  intro k z
  obtain ⟨ref,eq,half⟩ := first_data hc p l r i
  have go : 0 < chance s (screen (firstRef s i)) := by rw [half]; norm_num
  have reached : paid C hr x k z := (stagePaid hc p _ _ go).1
  obtain ⟨cond,_,mult⟩ := conditionalRead (A := screen d) hc p ref eq go (flipValid (rayData (received d)).2.2.1)
  have score : branchScore s i d = (1/2) * chance z (screen d) := by
    unfold branchScore
    rw [mult,half]
  have pos : 0 < chance z (screen d) ↔ 0 < branchScore s i d := by rw [score]; constructor <;> intro h <;> linarith
  exact ⟨reached,cond,score,(stageIff hc reached d n).trans pos,
    fun h => (stagePaid hc reached d n (pos.mpr h)).1⟩

private theorem entry_value (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Bool) (d : Room) :
    branchScore s i d = (1/2) * chance (firstOutput s i) (screen d) := by
  obtain ⟨_,eq,cost,_,_⟩ := physical_entry hc p l r i d 0
  rw [cost,eq]

private theorem own_opposite (p : paid C hr x w s) : chance s (screen (opposite s)) = 1 := by
  rw [otherWeight p,self_dark]; norm_num

/-- Adding the two actual stage contributions gives a half for every native
    screen. This sum is a predicted reading, with physical implementation
    of the ignored-outcome operation left as a separate question. -/
theorem sum_of_first_stages (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (d : Room) :
    branchScore s false d + branchScore s true d = 1/2 := by
  rw [entry_value hc p l r,entry_value hc p l r]
  change 1/2 * chance (after 0 s) (screen d) + 1/2 * chance (opposite (after 0 s)) (screen d) = 1/2
  linarith [(complementary (turnPaid p 0) d).2.2]

theorem no_single_stage_sum (hc : 1 ≤ C) (p : paid C hr x w s) (q : paid C hr y v u)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let probe : WordFrom Fr gTwo := ⟨gTwo,stageWord u 0⟩
    ¬ remaining C y v probe ∧
    (remaining C x (w.append (firstWord s false)) probe ∨ remaining C x (w.append (firstWord s true)) probe) ∧
    chance u (screen u) ≠ branchScore s false u + branchScore s true u := by
  intro probe
  have sum := sum_of_first_stages hc p l r u
  have a := (physical_entry hc p l r false u 0).2.2.2.1
  have b := (physical_entry hc p l r true u 0).2.2.2.1
  refine ⟨shuts hc q 0,?_,by rw [sum,self_dark]; norm_num⟩
  change remaining C x (w.append (firstWord s false)) ⟨gTwo,stageWord u 0⟩ ∨
    remaining C x (w.append (firstWord s true)) ⟨gTwo,stageWord u 0⟩
  rw [a,b]
  by_contra! h
  linarith

/-- Repeat A/B as the terminal tests. Both row and column totals agree with
    the original one-stage weights, because the diagonal is (1/2,1/2). -/
theorem repeat_table (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i j : Bool) :
    branchScore s i (firstRef s j) = (if i = j then 1/2 else 0) := by
  rw [entry_value hc p l r]
  have f := turnPaid p 0
  have rev : chance (opposite (after 0 s)) (screen (after 0 s)) = 1 :=
    (symmetric _ _).trans (own_opposite f)
  cases i <;> cases j <;>
    simp [firstOutput, firstRef, own_opposite f,self_dark,rev]

/-- Switch to C/D for the terminal. All four original paths have weight 1/4. -/
theorem crossed_table (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i j : Bool) :
    branchScore s i (secondRef s j) = 1/4 := by
  rw [entry_value hc p l r]
  have h : chance (after 0 s) (screen s) = 1/2 :=
    (symmetric _ _).trans (signature hc p l r).1
  obtain ⟨h1,h2⟩ := secondHalf hc p l r
  cases i <;> cases j <;> simp only [firstOutput,secondRef,Bool.false_eq_true,ite_false,ite_true]
  · rw [otherWeight p,h]; norm_num
  · rw [h]; norm_num
  · rw [h2]; norm_num
  · rw [h1]; norm_num

/-- With the very same fixed C/D words, skipping the preceding A/B question
    and adding over the alternatives give different columns. -/
theorem marginal_test (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i j : Bool) :
    (branchScore s i (firstRef s false) + branchScore s i (firstRef s true) =
      chance s (screen (firstRef s i))) ∧
    (branchScore s false (firstRef s j) + branchScore s true (firstRef s j) =
      chance s (screen (firstRef s j))) ∧
    (branchScore s i (secondRef s false) + branchScore s i (secondRef s true) =
      chance s (screen (firstRef s i))) ∧
    (branchScore s false (secondRef s j) + branchScore s true (secondRef s j) = 1/2) ∧
    (chance s (screen (secondRef s j)) = (if j then 0 else 1)) ∧
    (branchScore s false (secondRef s j) + branchScore s true (secondRef s j) ≠
      chance s (screen (secondRef s j))) := by
  have a := first_data hc p l r i |>.2.2
  have b := first_data hc p l r j |>.2.2
  rw [a,b]
  simp only [repeat_table hc p l r,crossed_table hc p l r]
  cases i <;> cases j <;> norm_num [secondRef,self_dark,own_opposite p]

/-- Both original launches reach an aligned, fully paid input to the tests. -/
theorem reached (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := APFOne.FirstPairRecord.start APFOne.TicksBeforePair.site b Seeker.Pair083.named83
    ∃ (extra : Offer) (s : Room), paid C hr x (Seeker.Domain089.serveThenSettle89.append extra) s ∧
      signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) := by
  intro hr x
  obtain ⟨extra,s,p,_,l,r⟩ := Seeker.Prediction312.prepare (launch C hc hr b).2.2.2.2.2.2.2.2.2.2.2
  exact ⟨extra,s,p,l,r⟩

end Astra.BoundaryAdditivity315
