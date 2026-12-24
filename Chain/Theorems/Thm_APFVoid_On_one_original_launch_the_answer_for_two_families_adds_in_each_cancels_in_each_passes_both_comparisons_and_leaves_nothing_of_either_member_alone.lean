/-
name: APFVoid_On_one_original_launch_the_answer_for_two_families_adds_in_each_cancels_in_each_passes_both_comparisons_and_leaves_nothing_of_either_member_alone
title: On one original launch the answer for two families adds in each, cancels in each, passes both comparisons, and leaves nothing of either member alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 039, two families and one measured answer on 096 (Closet void/two-families-096), 23 December 2026, 14:34. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. leftUnion, rightUnion, cancelLeft, cancelRight, singleton: for lists of any length.
 2. checks, four, likeLeft, likeRight: E10 = E01 and E11 = minus E00.
 3. retained, eraseLeft, eraseRight, sameKnock, noPrivate, noPrivateRight, changingWidth: the finished room, at fixed places.
note: The contact is supplied, and so is the list of encounters. That the ring it draws belongs to both is not shown. Earlier in the run the members are there. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_For_any_two_families_with_places_set_aside_the_paid_answers_at_the_end_give_the_sum_over_all_pairs_and_the_finished_rooms_are_the_same_exactly_when_that_sum_is
import Definitions.Def_APFVoid_WhatIsReadAtTheEndAndTheGridOfPairsOfTwoFamilies

set_option autoImplicit false

noncomputable section

namespace Astra.TwoFamilies096

open APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room keys)

open OccupiedFlight (charge)

open EmissionMultiplicity (source)

open TwoInputs096 (Phase answer turns)

open JointFlight096 (route)

open JointReading096 (Family J grid pairs score finalRoom raw)

variable (C : NNReal) (ok : 4≤cap C gTwo) (n m : ℕ)

include ok

theorem leftUnion (a a' b : Family) :
    J C n m (a++a') b = J C n m a b + J C n m a' b := by
  simp only [pairs C ok,score,List.map_append,List.sum_append]

theorem rightUnion (a b b' : Family) :
    J C n m a (b++b') = J C n m a b + J C n m a b' := by
  simp only [pairs C ok]
  induction a with
  | nil => simp [score]
  | cons x xs ih =>
    simp only [score,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at ih ⊢
    rw [ih]; ring

theorem cancelLeft (x : Phase) (b : Family) :
    J C n m [x,x+2] b=0 := by
  rw [pairs C ok]
  induction b with
  | nil => simp [score]
  | cons y ys ih =>
    simp only [score,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at ih ⊢
    rw [(turns x y).2.2.1]; omega

theorem cancelRight (a : Family) (y : Phase) :
    J C n m a [y,y+2]=0 := by
  rw [pairs C ok]
  induction a with
  | nil => simp [score]
  | cons x xs ih =>
    simp only [score,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at ih ⊢
    rw [(turns x y).2.2.2]; omega

theorem singleton (x y : Phase) : J C n m [x] [y]=answer (x,y) := by
  simp [pairs C ok,score]

theorem checks (x y : Phase) :
    J C n m [x+1] [y]=J C n m [x] [y+1] ∧
    J C n m [x+1] [y+1]= -J C n m [x] [y] := by
  simp only [singleton C ok]
  exact ⟨(turns x y).1,(turns x y).2.1⟩

theorem four :
    J C n m [0] [0]=1 ∧ J C n m [1] [0]= -1 ∧
    J C n m [0] [1]= -1 ∧ J C n m [1] [1]= -1 := by
  simp only [singleton C ok]
  exact TwoInputs096.calibration

theorem likeLeft (x y : Phase) :
    J C n m [x,x] [y] = 2*answer (x,y) := by
  rw [show [x,x]=[x]++[x] from rfl,leftUnion C ok,singleton C ok,two_mul]

theorem likeRight (x y : Phase) :
    J C n m [x] [y,y] = 2*answer (x,y) := by
  rw [show [y,y]=[y]++[y] from rfl,rightUnion C ok,singleton C ok,two_mul]

/-- In the two allocations the entire reached state, spent union, and
    every later paid trial agree on equal readings. -/
theorem retained (a b c d : Family)
    (ha : a.length≤n) (hb : b.length≤m) (hc : c.length≤n) (hd : d.length≤m)
    (equal : J C n m a b=J C n m c d) :
    let l := grid n m a b
    let r := grid n m c d
    finalRoom l=finalRoom r ∧ charge (route l)=keys ∧ charge (route r)=keys ∧
    ∀ {g : Ctx} (w : Word Fr gTwo g), InClass C gTwo source ⟨g,(route l).append w⟩ ↔
      InClass C gTwo source ⟨g,(route r).append w⟩ := by
  have eq := (raw C ok n m a b c d ha hb hc hd).mpr equal
  exact ⟨eq,(JointFlight096.whole _).2,(JointFlight096.whole _).2,
    (JointReading096.allTests C ok _ _).mpr eq⟩

theorem eraseLeft (a a' b : Family) (x : Phase)
    (fits : (a++[x,x+2]++a').length≤n) (other : b.length≤m) :
    finalRoom (grid n m (a++[x,x+2]++a') b) = finalRoom (grid n m (a++a') b) := by
  apply (raw C ok n m _ _ _ _ fits other (by simp at fits ⊢; omega) other).mpr
  rw [leftUnion C ok,leftUnion C ok,leftUnion C ok,cancelLeft C ok,add_zero]

theorem eraseRight (a b b' : Family) (y : Phase)
    (other : a.length≤n) (fits : (b++[y,y+2]++b').length≤m) :
    finalRoom (grid n m a (b++[y,y+2]++b')) = finalRoom (grid n m a (b++b')) := by
  apply (raw C ok n m _ _ _ _ other fits other (by simp at fits ⊢; omega)).mpr
  rw [rightUnion C ok,rightUnion C ok,rightUnion C ok,cancelRight C ok,add_zero]

theorem sameKnock (x y : Phase) :
    finalRoom (grid 1 1 [x+1] [y])=finalRoom (grid 1 1 [x] [y+1]) := by
  exact (raw C ok 1 1 _ _ _ _ (by simp) (by simp)
    (by simp) (by simp)).mpr (checks C ok 1 1 x y).1

/-- Even a statistic of one presented phase must be constant if the finished
    room supplies it independently of its mate, on all sixteen settings. -/
theorem noPrivate {D : Type} (f : Room → D) (g : Phase → D)
    (left : ∀ x y : Phase, f (finalRoom (grid 1 1 [x] [y]))=g x) :
    ∀ x : Phase, g x=g 0 := by
  have step (x : Phase) : g (x+1)=g x := by
    rw [← left (x+1) 0,← left x (0+1),sameKnock C ok]
  intro x
  fin_cases x
  · rfl
  · exact step 0
  · exact (step 1).trans (step 0)
  · exact (step 2).trans ((step 1).trans (step 0))

theorem noPrivateRight {D : Type} (f : Room → D) (g : Phase → D)
    (right : ∀ x y : Phase, f (finalRoom (grid 1 1 [x] [y]))=g y) :
    ∀ y : Phase, g y=g 0 := by
  have step (y : Phase) : g (y+1)=g y := by
    rw [← right 0 (y+1),← right (0+1) y,sameKnock C ok]
  intro y
  fin_cases y
  · rfl
  · exact step 0
  · exact (step 1).trans (step 0)
  · exact (step 2).trans ((step 1).trans (step 0))

/-- Without reserving the same comparison slots, even a zero joint reading
    need not hide the number of pairs. -/
theorem changingWidth :
    J C 0 0 [0,2] [0] = J C 0 0 [] [0] ∧
    finalRoom (grid 0 0 [0,2] [0]) ≠ finalRoom (grid 0 0 [] [0]) := by
  constructor
  · rw [pairs C ok,pairs C ok]; decide +kernel
  · intro h
    have bad := ((JointReading096.erased C ok _ _).mp h).1
    exact (by decide : (grid 0 0 [0,2] [0]).length ≠ (grid 0 0 [] [0]).length) bad

end Astra.TwoFamilies096
