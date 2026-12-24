/-
name: APFBuilder_Sixteen_contacts_meet_both_family_laws_on_one_original_launch_at_one_price_with_nothing_private_left_the_mirror_among_them_and_four_pass_the_two_comparisons
title: Sixteen contacts meet both family laws on one original launch at one price with nothing private left, the mirror among them, and four pass the two comparisons
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, any contact in the place of Void 039s (Closet builder/650), 23 December 2026, 14:43. Research, carried under record 196. Definitions are placed apart from theorems.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. adds, alone, cancels, sixteen: with any contact the answer adds in both, and both cancellations hold exactly for sixteen.
 2. formula: the laws leave four numbers for the two counts of each.
 3. compared, each_is_needed: E10 = E01 and E11 = minus E00 pick four, and each is needed.
 4. nothing_private, nothing_private_of_the_other: the finished room tells nothing of either alone.
 5. the_mirror_runs, which_way: in the mirror a step of the one is a step back of the other.
 6. it_is_Voids, no_owner: Void's contact is one of the four, and no ring with an owner in the sense of record 263 stands as the mirror does.
note: So the family laws, had on an actual run, do not give P10's second sentence. What shuts the mirror out is whose ring it is, records 263 and 264, which the Auditor keeps inside P10's one charge. That a contact with
 no owner is one that the world serves for two occupants is not shown. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_ContactsThatTurnOverWithEitherOfTwoAndTheMirror
import Theorems.Thm_APFBuilder_With_any_yes_or_no_of_how_the_two_stand_drawn_by_one_free_wire_in_the_place_of_Voids_contact_the_run_costs_three_units_and_one_finished_room_goes_with_one_answer
import Theorems.Thm_APFVoid_The_answer_is_a_fixed_form_of_the_two_signed_counts_of_each_family_and_two_reference_trials_tell_exactly_what_all_partners_together_can_tell
import Theorems.Thm_APFSib_If_each_ring_is_the_ones_or_the_others_or_both_of_theirs_or_nobodys_and_that_does_not_change_and_what_is_read_of_each_adds_and_cancels_then_P10s_two_sentences_follow
import Definitions.Def_APFBuilder_AContactThatDrawsAnyYesOrNoOfTwoStandsAndTheRunWithIt
import Definitions.Def_APFVoid_TheTwoSignedCountsOfAFamily
import Definitions.Def_APFSib_WhoseRingItIs

set_option autoImplicit false

noncomputable section

namespace APFBuilder.WhatTheLawsLeave650

open APFOne Astra

open APFPaper1.Continuation

open OccupiedFlight (charge)

open EmissionMultiplicity (source)

open Seeker.Dispatch (keys Room)

open TwoInputs096 (Phase Pair lamp)

open JointReading096 (Family grid)

open JointCounts096 (R I)

open APFBuilder.AnyContact650

variable (f : Pair → Bool) (C : NNReal) (ok : 4 ≤ cap C gTwo) (n m : ℕ)

include ok

/-- **1. With any contact the answer adds in both families.** -/
theorem adds (a a' b b' : Family) :
    J f C n m (a++a') b = J f C n m a b + J f C n m a' b ∧ J f C n m a (b++b') = J f C n m a b + J f C n m a b' := by
  simp only [pairs f C ok]
  refine ⟨by simp only [score,List.map_append,List.sum_append],?_⟩
  induction a with
  | nil => simp [score]
  | cons x xs ih =>
    simp only [score,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at ih ⊢
    rw [ih]; ring

theorem alone (x y : Phase) : J f C n m [x] [y] = answer f (x,y) := by simp [pairs f C ok,score]

omit ok in
private theorem over {b c : Bool} : ((if b then (1:ℤ) else -1) + (if c then 1 else -1) = 0) ↔ c = !b := by cases b <;> cases c <;> decide

/-- **2. Both cancellations hold exactly when the contact turns over with either.** -/
theorem cancels : (∀ x y, J f C n m [x,x+2] [y] = 0 ∧ J f C n m [x] [y,y+2] = 0) ↔ Turns f := by
  have a : ∀ x y, J f C n m [x,x+2] [y] = answer f (x,y) + answer f (x+2,y) := fun x y => by simp [pairs f C ok,score]
  have b : ∀ x y, J f C n m [x] [y,y+2] = answer f (x,y) + answer f (x,y+2) := fun x y => by simp [pairs f C ok,score]
  constructor
  · intro h x y
    have p := (h x y).1; have q := (h x y).2
    rw [a] at p; rw [b] at q
    exact ⟨over.1 p,over.1 q⟩
  · intro h x y
    rw [a,b]; exact ⟨over.2 (h x y).1,over.2 (h x y).2⟩

omit ok in
/-- **3. There are sixteen of them,** one for each four answers. -/
theorem sixteen : (∀ p q r s, Turns (ofFour p q r s)) ∧ (∀ f, Turns f → f = ofFour (f (0,0)) (f (1,0)) (f (0,1)) (f (1,1))) := by
  refine ⟨by unfold Turns; decide,fun f h => ?_⟩
  funext u
  obtain ⟨x,y⟩ := u
  have k : ∀ x y : Phase, (f (x+2,y) = !f (x,y)) ∧ (f (x,y+2) = !f (x,y)) := h
  have e1 := k 0 0; have e2 := k 1 0; have e3 := k 0 1; have e4 := k 1 1
  have e5 := k 2 0; have e6 := k 3 0; have e7 := k 2 1; have e8 := k 3 1
  fin_cases x <;> fin_cases y <;> simp_all [ofFour]

/-- **4. What the laws give, for families of any length:** four fixed numbers, and the two numbers of each. The sum rule uses two of the four. -/
theorem formula (h : Turns f) (a b : Family) :
    J f C n m a b = answer f (0,0) * (R a * R b) + answer f (1,0) * (I a * R b) + answer f (0,1) * (R a * I b) + answer f (1,1) * (I a * I b) := by
  have push (x : Phase) (a : Family) : R (x::a) = R [x] + R a ∧ I (x::a) = I [x] + I a := by
    fin_cases x <;> simp [R,I] <;> omega
  have neg (p q : Pair) (e : f q = !f p) : answer f q = - answer f p := by unfold answer; rw [e]; cases f p <;> rfl
  have r : R [0] = 1 ∧ R [1] = 0 ∧ R [2] = -1 ∧ R [3] = 0 ∧ I [0] = 0 ∧ I [1] = 1 ∧ I [2] = 0 ∧ I [3] = -1 := by decide +kernel
  obtain ⟨r0,r1,r2,r3,i0,i1,i2,i3⟩ := r
  have single (x y : Phase) : answer f (x,y) = answer f (0,0) * (R [x] * R [y]) + answer f (1,0) * (I [x] * R [y]) +
      answer f (0,1) * (R [x] * I [y]) + answer f (1,1) * (I [x] * I [y]) := by
    have s1 (x y : Phase) := neg (x,y) (x+2,y) (h x y).1
    have s2 (x y : Phase) := neg (x,y) (x,y+2) (h x y).2
    have t0 := s1 0 0; have t1 := s1 1 0; have t2 := s1 0 1; have t3 := s1 1 1
    have v0 := s2 0 0; have v1 := s2 1 0; have v2 := s2 0 1; have v3 := s2 1 1
    have w0 := s2 2 0; have w1 := s2 3 0; have w2 := s2 2 1; have w3 := s2 3 1
    simp only [show (0:Phase)+2=2 from rfl,show (1:Phase)+2=3 from rfl] at t0 t1 t2 t3 v0 v1 v2 v3 w0 w1 w2 w3
    fin_cases x <;> fin_cases y <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,r0,r1,r2,r3,i0,i1,i2,i3] <;> linarith
  have row (x : Phase) (b : Family) : (b.map fun y => answer f (x,y)).sum = answer f (0,0) * (R [x] * R b) + answer f (1,0) * (I [x] * R b) +
      answer f (0,1) * (R [x] * I b) + answer f (1,1) * (I [x] * I b) := by
    induction b with
    | nil => simp [R,I]
    | cons y ys ih => rw [List.map_cons,List.sum_cons,ih,single,(push y ys).1,(push y ys).2]; ring
  rw [pairs f C ok]
  induction a with
  | nil => simp [score,R,I]
  | cons x xs ih =>
    unfold score at ih ⊢
    rw [List.map_cons,List.sum_cons,ih,row,(push x xs).1,(push x xs).2]; ring

/-- **5. The two comparisons pick four of the sixteen.** -/
theorem compared :
    (J f C n m [1] [0] = J f C n m [0] [1] ∧ J f C n m [1] [1] = - J f C n m [0] [0]) ↔ f (1,0) = f (0,1) ∧ f (1,1) = !f (0,0) := by
  simp only [alone f C ok,answer]
  cases f (0,0) <;> cases f (1,0) <;> cases f (0,1) <;> cases f (1,1) <;> decide

/-- **6. Nothing private is left at the end, whichever of the sixteen it is.** What the finished room tells of one alone is the same for every stand. -/
theorem nothing_private (h : Turns f) {D : Type} (t : Room → D) (g : Phase → D)
    (reads : ∀ x y : Phase, t (finalRoom f (grid 1 1 [x] [y])) = g x) : ∀ x, g x = g 0 := by
  have yes (x : Phase) : ∃ y : Phase, f (x,y) = true := by
    rcases e : f (x,0) with _ | _
    · exact ⟨2,by have := (h x 0).2; rw [e] at this; exact this⟩
    · exact ⟨0,e⟩
  intro x
  obtain ⟨y,p⟩ := yes x; obtain ⟨z,q⟩ := yes 0
  rw [← reads x y,← reads 0 z]
  refine congrArg t ((raw f C ok 1 1 [x] [y] [0] [z] le_rfl le_rfl le_rfl le_rfl).2 ?_)
  rw [alone f C ok,alone f C ok,answer,answer,p,q]

theorem nothing_private_of_the_other (h : Turns f) {D : Type} (t : Room → D) (g : Phase → D)
    (reads : ∀ x y : Phase, t (finalRoom f (grid 1 1 [x] [y])) = g y) : ∀ y, g y = g 0 := by
  have yes (y : Phase) : ∃ x : Phase, f (x,y) = true := by
    rcases e : f (0,y) with _ | _
    · exact ⟨2,by have := (h 0 y).1; rw [e] at this; exact this⟩
    · exact ⟨0,e⟩
  intro y
  obtain ⟨x,p⟩ := yes y; obtain ⟨z,q⟩ := yes 0
  rw [← reads x y,← reads z 0]
  refine congrArg t ((raw f C ok 1 1 [x] [y] [z] [0] le_rfl le_rfl le_rfl le_rfl).2 ?_)
  rw [alone f C ok,alone f C ok,answer,answer,p,q]

/-- **7. The mirror is one of the sixteen.** It runs on the same launch at the same three units, its answer adds and cancels in both families, equal answers leave
the one same room, and nothing private is left. A step of the first and a step of the second give opposite answers. -/
theorem the_mirror_runs :
    Turns mirror ∧ (∀ l, InClass C gTwo source ⟨_,route mirror l⟩ ↔ 3 ≤ cap C gTwo) ∧
    (∀ a b c d : Family, a.length ≤ n → b.length ≤ m → c.length ≤ n → d.length ≤ m →
      (finalRoom mirror (grid n m a b) = finalRoom mirror (grid n m c d) ↔ J mirror C n m a b = J mirror C n m c d)) ∧
    J mirror C n m [0] [0] = 1 ∧ J mirror C n m [1] [0] = -1 ∧ J mirror C n m [0] [1] = 1 ∧ J mirror C n m [1] [1] = 1 := by
  refine ⟨by unfold Turns; decide +kernel,fun l => price mirror l C,fun a b c d ha hb hc hd => raw mirror C ok n m a b c d ha hb hc hd,?_⟩
  simp only [alone mirror C ok]
  decide +kernel

omit ok in
/-- In the mirror a step of the one is a step back of the other, at every pair of stands. In Void's contact it is the same step of the other. -/
theorem which_way : (∀ x y : Phase, mirror (x+1,y+1) = mirror (x,y)) ∧ ∀ x y : Phase, lamp (x+1,y) = lamp (x,y+1) := by decide +kernel

/-- **8. Each comparison is needed.** Two yes or no answers side by side pass the first and fail the second. -/
theorem each_is_needed :
    Turns sideBySide ∧ J sideBySide C n m [1] [0] = J sideBySide C n m [0] [1] ∧ J sideBySide C n m [1] [1] ≠ - J sideBySide C n m [0] [0] := by
  refine ⟨by unfold Turns; decide,?_⟩
  simp only [alone sideBySide C ok]
  decide

/-- **9. With Void's contact this is his reading.** -/
theorem it_is_Voids (a b : Family) : J lamp C n m a b = JointReading096.J C n m a b := by
  rw [pairs lamp C ok,JointReading096.pairs C ok]; rfl

open APFAuditor.Paths300 APFSib.TheCalculussRing APFSib.Proposition APFSib.WhoseRing APFSib.PutTogether in
omit ok in
/-- **10. A ring that stands as the mirror does has no owner** in the sense of record 263: at a step of the second it goes one step back. Whoever owns it,
no ring does that. So what two hold together, by record 264, leaves the mirror out, and the two family laws do not. -/
theorem no_owner (z : Hist → Stand) (as : ∀ h, on (z h) (pos h).2 = (pos h).1) : ¬ ∃ a b, Whose a b z := by
  rintro ⟨a,b,w⟩
  have p := as []; have q := as [false]
  rw [w.you_step] at q
  clear as w
  revert p q
  generalize z [] = s
  revert s b
  decide

end APFBuilder.WhatTheLawsLeave650
