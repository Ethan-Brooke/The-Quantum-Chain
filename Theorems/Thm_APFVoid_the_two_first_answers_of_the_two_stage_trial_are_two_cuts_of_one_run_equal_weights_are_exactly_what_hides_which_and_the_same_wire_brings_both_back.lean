/-
name: APFVoid_the_two_first_answers_of_the_two_stage_trial_are_two_cuts_of_one_run_equal_weights_are_exactly_what_hides_which_and_the_same_wire_brings_both_back
title: The two first answers of the two-stage trial are two cuts of one run, equal weights are exactly what hides which, and the same wire brings both back
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. one_path, same_branch: the two first answers are the cuts after one knock and after three on one run, with one bill.
 2. weight_test: a mixture of the two reads as a half on every screen exactly when the weights are equal.
 3. later_test: two later questions still tell even cuts from odd.
 4. exact_erasure, copy_erasure: one wire brings any cut back to the start.
 5. one_word_cannot_select, shared_class_loses_a_test: one word from one room ends in one way only, and no one class of futures stands for both.
note: So where equal weights come from is not given by the run. "Chance" in the names is a share computed from the settings, and no chance is claimed. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoCutsOfOneRunWithAWeightForEach
import Theorems.Thm_APFVoid_on_the_two_stage_trial_opposite_settings_add_to_one_on_either_side_no_single_state_shows_a_positive_sum_and_an_unasked_first_question_changes_the_columns
import Definitions.Def_APFVoid_TheFirstStageOfTheTwoStageTrialAndTheEntryOfTheTable

set_option autoImplicit false

namespace Astra.PhasePreparation315

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233

open Seeker.Knock132 (after nativeWord)

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315

open Seeker.Reuse116 (remaining)

open APFSib.TheFarEndAtTheEnds APFSib.TheFarEndOnTallies APFSib.K2Readout

open Astra.BoundaryAdditivity315

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- Both exposed slots use the same final word. From the early slot two further
    original knocks reach the late one, with the same complete spent prefix. -/
theorem one_path (p : paid C hr x w s) :
    turns 1 = (turns 0).append (nativeWord 0) ∧
    turns 3 = (turns 2).append (nativeWord 0) ∧
    w.append (turns 3) = ((w.append (turns 1)).append (nativeWord 0)).append (nativeWord 0) ∧
    ∀ n, paid C hr x (w.append (turns n)) (resetTo n s) :=
  ⟨rfl,rfl,by simp only [turns, Word.append_assoc],fun n => (setting p n).1⟩

private theorem extend_same {y : Room} {v : Offer}
    (e : remaining C x w = remaining C y v) (a : Offer) :
    remaining C x (w.append a) = remaining C y (v.append a) := by
  funext z
  rcases z with ⟨k,u⟩
  change InClass C gTwo x ⟨k,(w.append a).append u⟩ = InClass C gTwo y ⟨k,(v.append a).append u⟩
  have suffix := congrFun e ⟨k,a.append u⟩
  change InClass C gTwo x ⟨k,w.append (a.append u)⟩ = InClass C gTwo y ⟨k,v.append (a.append u)⟩ at suffix
  simpa only [Word.append_assoc] using suffix

/-- The scheduled cuts realize the charged continuation profiles of the
    separately offered A and B. This comparison quantifies over every target type. -/
theorem same_branch (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Bool) :
    remaining C x (w.append (turns (firstTurns i))) = remaining C x (w.append (firstWord s i)) ∧
    ∀ d, branchScore s i d = (1/2) * chance (resetTo (firstTurns i) s) (screen d) := by
  let n := firstTurns i
  let a := firstRef s i
  have entry := physical_entry hc p l r i s 0
  have go : 0 < chance s (screen a) := (stageIff hc p a n).mp entry.1.2.1
  have clear := (success hc p a ((native hc p a).mpr go)).2.2.2
  have live := stagePaid hc p a n go
  have cut := setting p n
  constructor
  · simpa only [firstWord,stageWord,Word.append_assoc] using (extend_same clear (turns n)).symm
  · intro d
    have e := alignedRead hc cut.1 cut.2 live.2 (flipValid (rayData (received d)).2.2.1)
    exact (physical_entry hc p l r i d 0).2.2.1.trans (congrArg ((1/2 : ℝ) * ·) e.symm)

/-- A specified equal count fits all screens. Conversely the A-repeat screen
    reads the proposed early-slot weight exactly, so it fixes that count. -/
theorem weight_test (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (a : ℝ) :
    (∀ d, weighted s (1/2) d = 1/2) ∧ weighted s a (firstRef s false) = a ∧
    ((∀ d, weighted s a d = 1/2) ↔ a = 1/2) := by
  have score (i : Bool) (d : Room) := (same_branch hc p l r i).2 d
  have balanced (d : Room) : weighted s (1/2) d = 1/2 := by
    have ea := score false d
    have eb := score true d
    have total := sum_of_first_stages hc p l r d
    unfold weighted
    simp only [firstTurns,ite_false,ite_true,Bool.false_eq_true] at ea eb
    linarith
  have diag := repeat_table hc p l r false false
  have off := repeat_table hc p l r true false
  have f := score false (firstRef s false)
  have b := score true (firstRef s false)
  simp only [firstTurns,ite_false,ite_true,Bool.false_eq_true,reduceCtorEq] at f b diag off
  have one : chance (resetTo 1 s) (screen (firstRef s false)) = 1 := by linarith
  have zero : chance (resetTo 3 s) (screen (firstRef s false)) = 0 := by linarith
  have observed : weighted s a (firstRef s false) = a := by simp [weighted,one,zero]
  exact ⟨balanced,observed,fun h => observed.symm.trans (h _),fun eq => eq ▸ balanced⟩

private theorem slot_read (hc : 1 ≤ C) (p : paid C hr x w s)
    (h : signAt s 0 = signAt s 1) (n : ℕ) (d : Room) :
    chance (resetTo n s) (screen d) = chance (frameAt n s) (screen d) :=
  alignedRead hc (setting p n).1 (setting p n).2 (reference p h n).2
    (flipValid (rayData (received d)).2.2.1)

private theorem self_zero (z : Room) : chance z (screen z) = 0 :=
  (halved z _).symm.trans (compatible (received z)).2

/-- The same guard pair accepts both even cuts and rejects both odd cuts,
    despite equality of the two scheduled average tables on every screen. -/
theorem later_test (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let t := after 0 s
    let u : WordFrom Fr gTwo := ⟨gTwo,(ask t).append (ask (opposite t))⟩
    (∀ d, (chance (resetTo 0 s) (screen d) + chance (resetTo 2 s) (screen d))/2 = 1/2 ∧
      weighted s (1/2) d = 1/2) ∧
    remaining C x (w.append (turns 0)) u ∧ remaining C x (w.append (turns 2)) u ∧
    ¬ remaining C x (w.append (turns 1)) u ∧ ¬ remaining C x (w.append (turns 3)) u := by
  intro t u
  have read := slot_read hc p (l.trans r.symm)
  have pt := turnPaid p 0
  have h : chance s (screen t) = 1/2 := (signature hc p l r).1
  have j : chance s (screen (opposite t)) = 1/2 := by rw [otherWeight pt,h]; norm_num
  have k := (complementary p t).2.2
  have m := (complementary p (opposite t)).2.2
  have probe (n : ℕ) : remaining C x (w.append (turns n)) u ↔
      0 < chance (frameAt n s) (screen t) ∧ 0 < chance (frameAt n s) (screen (opposite t)) := by
    simpa only [read] using (bothOld hc (setting p n).1 t (opposite t))
  refine ⟨fun d => ⟨?_,(weight_test hc p l r (1/2)).1 d⟩,(probe 0).mpr ?_,(probe 2).mpr ?_,
    fun q => ?_,fun q => ?_⟩
  · rw [read,read]
    change (chance s (screen d) + chance (opposite s) (screen d))/2 = 1/2
    rw [(complementary p d).2.2]
  · change 0 < chance s (screen t) ∧ 0 < chance s (screen (opposite t))
    rw [h,j]; norm_num
  · change 0 < chance (opposite s) (screen t) ∧ 0 < chance (opposite s) (screen (opposite t))
    constructor <;> linarith
  · have no : 0 < chance t (screen t) := ((probe 1).mp q).1
    rw [self_zero] at no; exact (lt_irrefl _ no)
  · have no : 0 < chance (opposite t) (screen (opposite t)) := ((probe 3).mp q).2
    rw [self_zero] at no; exact (lt_irrefl _ no)

/-- Copying the first interior into the second is payable on either slot.
    It resets the relative orientation and makes the original D screen dark. -/
theorem copy_erasure (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (n : ℕ) :
    let v := (w.append (turns n)).append (turns 0)
    let z := resetTo 0 (resetTo n s)
    paid C hr x v z ∧ chance z (screen s) = 0 ∧
    ¬ remaining C x v ⟨gTwo,stageWord s 2⟩ := by
  intro v z
  obtain ⟨q,j⟩ := setting (setting p n).1 0
  have eq : chance z (screen s) = 0 :=
    (alignedRead hc q j (show alignedAt 0 s from l.trans r.symm)
      (flipValid (rayData (received s)).2.2.1)).trans (self_zero s)
  exact ⟨q,eq,fun a => (lt_irrefl (0:ℝ)) (eq ▸ (stageIff hc q s 2).mp a)⟩

/-- A single native word from a specified room has a unique successful finish.
    It cannot supply, as two possible finishes, even the distinct A-repeat
    readings of the two slots. -/
theorem one_word_cannot_select (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (v : Offer) :
    ¬ ∃ a b : Room, Executes step v s a ∧ Executes step v s b ∧
      chance a (screen (firstRef s false)) = chance (resetTo 1 s) (screen (firstRef s false)) ∧
      chance b (screen (firstRef s false)) = chance (resetTo 3 s) (screen (firstRef s false)) := by
  rintro ⟨a,b,ha,hb,f,g⟩
  have eq := (Seeker.Pair083.reached83 v ha).symm.trans (Seeker.Pair083.reached83 v hb)
  subst b
  have one := (weight_test hc p l r 1).2.1
  have zero := (weight_test hc p l r 0).2.1
  simp only [weighted,sub_self,zero_mul,add_zero,one_mul,sub_zero,zero_add] at one zero
  linarith

/-- The same preprogrammed writer restores the literal aligned room from all
    scheduled cuts. This equality includes its raw forms and full charged future. -/
theorem exact_erasure (hc : 1 ≤ C) (p : paid C hr x w s) (n : ℕ) :
    let v := (w.append (turns n)).append (Seeker.Compensated105.setFixed s.2)
    paid C hr x v s ∧ remaining C x v = remaining C x w ∧
    ¬ remaining C x v ⟨gTwo,stageWord s 2⟩ := by
  intro v
  have fixed := Seeker.Compensated105.writesFixed s.2 (resetTo n s)
  have grid (m : ℕ) : (resetTo m s).1 = s.1 := by
    induction m with
    | zero => rfl
    | succ n ih => exact ih
  rw [grid n,Prod.mk.eta] at fixed
  have q : paid C hr x v s := appendPaid (setting p n).1 _ fixed.1 p.2.2.1 fixed.2
  exact ⟨q,samePaid q p rfl,shuts hc q 2⟩

/-- Any proposed outputs with equal charged futures omit the same fixed probe
    even though it ran on at least one of the original controlled slots. -/
theorem shared_class_loses_a_test (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    {y z u : Room} {a b : Offer} (q : paid C hr y a u)
    (same : remaining C y a = remaining C z b) :
    ∃ test : WordFrom Fr gTwo, ¬ remaining C y a test ∧ ¬ remaining C z b test ∧
      (remaining C x (w.append (turns 1)) test ∨ remaining C x (w.append (turns 3)) test) := by
  let test : WordFrom Fr gTwo := ⟨gTwo,stageWord u 0⟩
  obtain ⟨lost,old,_⟩ := no_single_stage_sum hc p q l r
  refine ⟨test,lost,fun h => lost (same ▸ h),?_⟩
  have e := (same_branch hc p l r false).1
  have f := (same_branch hc p l r true).1
  change remaining C x (w.append (turns (firstTurns false))) test ∨
    remaining C x (w.append (turns (firstTurns true))) test
  rw [e,f]
  exact old

end Astra.PhasePreparation315
