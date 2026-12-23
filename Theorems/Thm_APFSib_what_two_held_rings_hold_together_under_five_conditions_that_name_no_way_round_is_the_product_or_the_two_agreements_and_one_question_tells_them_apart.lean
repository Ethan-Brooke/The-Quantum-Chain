/-
name: APFSib_what_two_held_rings_hold_together_under_five_conditions_that_name_no_way_round_is_the_product_or_the_two_agreements_and_one_question_tells_them_apart
title: What two held rings hold together, under five conditions that name no way round, is the product or the two agreements, and one question tells them apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the joint reviewed, Closet 793e464bb, 22 December 2026, on the author's word to him of 20:36, "Let's review all the recent work by seo and void on the joint"; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. two_ways: a reading of the sixteen settings of two knocked rings that meets `HeldTogether` tells them apart just as the product does, or just as the two agreements do.
 2. if_turning_both_shows, if_it_does_not: with the two alike, turn both once. If it shows, it is the product, and if not, the agreements.
 3. a_turn_of_either: in the first case a knock of either is one and the same, and a knock of both is a half turn of one. alone_there_is_none: if a knock of both is no change, there is neither.
 4. on_every_joint: for a reading that adds, into a group where only nought doubles to nought, the same on every joint of whole numbers.
 5. the_product_is_one, the_agreements_are_the_other, the_corners: both are there. without_blind to without_half: each condition is needed.
note: The conditions are premises. `stays` and `twice` are not sourced for what two occupants hold. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoHeldRingsHoldTogetherAskedFiveThingsTheProductAndTheTwoAgreements

set_option autoImplicit false

namespace APFSib.WaysToHoldTogether

/-- Turning both over is nothing to what they hold. It follows, and is not asked. -/
theorem turning_both_over {Y : Type*} {R : Knocks → Y} {T : Y → Y} (h : HeldTogether R T) :
    ∀ a b, R (a + 2, b + 2) = R (a, b) := by
  intro a b
  have e : ∀ x : ZMod 4, x + 2 + 2 = x := by decide
  rw [← h.blind (a+2) (b+2), ← h.twice b (a+2), h.blind (a+2) b, h.twice (a+2) b, e]

private theorem table {Y : Type*} {R : Knocks → Y} (raw : ∀ a b, R (a + 2, b + 2) = R (a, b))
    (blind : ∀ a b, R (b, a) = R (a, b)) :
    R (2,2) = R (0,0) ∧ R (0,2) = R (2,0) ∧ R (3,1) = R (1,3) ∧ R (3,3) = R (1,1) ∧
    R (1,0) = R (0,1) ∧ R (2,3) = R (0,1) ∧ R (3,2) = R (0,1) ∧
    R (2,1) = R (1,2) ∧ R (3,0) = R (1,2) ∧ R (0,3) = R (1,2) := by
  have h1 := raw 0 0; have h2 := blind 2 0; have h3 := blind 1 3; have h4 := raw 1 1
  have h5 := blind 0 1; have h6 := raw 0 1; have h7 := raw 1 0
  have h8 := blind 1 2; have h9 := raw 1 2; have h10 := raw 2 1
  have e1 : (0:ZMod 4)+2 = 2 := by decide
  have e2 : (1:ZMod 4)+2 = 3 := by decide
  have e3 : (2:ZMod 4)+2 = 0 := by decide
  simp only [e1, e2, e3] at *
  exact ⟨h1, h2, h3, h4, h5, h6, h7.trans h5, h8, h9, h10.trans h8⟩

/-- the four equalities that make a reading the product, or the agreements -/
private theorem which {Y : Type*} {R : Knocks → Y} {T : Y → Y} (h : HeldTogether R T) :
    (R (1,3) = R (0,0) ∧ R (1,1) = R (2,0)) ∨ (R (1,1) = R (0,0) ∧ R (1,3) = R (2,0)) := by
  obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8,t9,t10⟩ := table (turning_both_over h) h.blind
  have e1 : (0:ZMod 4)+2 = 2 := by decide
  have e2 : (1:ZMod 4)+2 = 3 := by decide
  have e3 : (2:ZMod 4)+2 = 0 := by decide
  have e4 : (0:ZMod 4)+1 = 1 := by decide
  have e5 : (1:ZMod 4)+1 = 2 := by decide
  have e6 : (2:ZMod 4)+1 = 3 := by decide
  have e7 : (3:ZMod 4)+1 = 0 := by decide
  have w1 := h.twice 0 0; have w2 := h.twice 2 0; have w3 := h.twice 1 3; have w4 := h.twice 1 1
  have w5 := h.twice 0 1; have w6 := h.twice 1 2
  have k1 := h.knock 0 0; have k2 := h.knock 1 0; have k3 := h.knock 2 0; have k4 := h.knock 3 0
  have k5 := h.knock 0 1; have k6 := h.knock 1 1; have k7 := h.knock 2 1; have k8 := h.knock 3 1
  have f1 := h.half 0 0; have f2 := h.half 1 1; have f3 := h.half 0 1
  simp only [e1,e2,e3,e4,e5,e6,e7,t3,t4,t5,t7,t8,t9] at w1 w2 w3 w4 w5 w6 k1 k2 k3 k4 k5 k6 k7 k8 f1 f2 f3
  have six : ∀ c d, R (c,d) = R (0,0) ∨ R (c,d) = R (2,0) ∨ R (c,d) = R (1,3) ∨ R (c,d) = R (1,1) ∨
      R (c,d) = R (0,1) ∨ R (c,d) = R (1,2) := by
    intro c d
    have four : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases four c with rfl | rfl | rfl | rfl <;> rcases four d with rfl | rfl | rfl | rfl <;>
      simp only [t1,t2,t3,t4,t5,t6,t7,t8,t9,t10, true_or, or_true]
  obtain ⟨c1,d1,s1⟩ := h.stays 0 0
  obtain ⟨c2,d2,s2⟩ := h.stays 1 3
  obtain ⟨c3,d3,s3⟩ := h.stays 0 1
  have q1 := six c1 d1; have q2 := six c2 d2; have q3 := six c3 d3
  rw [← s1] at q1; rw [← s2] at q2; rw [← s3] at q3
  clear s1 s2 s3 six t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h
  generalize R (0,0) = p at *; generalize R (2,0) = p' at *; generalize R (1,3) = q at *
  generalize R (1,1) = q' at *; generalize R (0,1) = r at *; generalize R (1,2) = r' at *
  clear e1 e2 e3 e4 e5 e6 e7
  rcases q1 with e | e | e | e | e | e <;> rcases q2 with e' | e' | e' | e' | e' | e' <;>
    rw [e] at w1 <;> rw [e'] at w3 <;>
    rcases q3 with e'' | e'' | e'' | e'' | e'' | e'' <;> rw [e''] at w5 <;> grind

private theorem four (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide

/-- the four readings that are told apart in either case -/
private theorem apart {Y : Type*} {R : Knocks → Y} {T : Y → Y} (h : HeldTogether R T) :
    R (0,1) ≠ R (0,0) ∧ R (2,0) ≠ R (0,0) ∧ R (1,2) ≠ R (0,0) ∧ R (2,0) ≠ R (0,1) ∧
    R (1,2) ≠ R (0,1) ∧ R (1,2) ≠ R (2,0) := by
  obtain ⟨-,-,-,-,t5,-,-,t8,t9,-⟩ := table (turning_both_over h) h.blind
  have k1 := h.knock 0 0; have k2 := h.knock 1 0; have k3 := h.knock 2 0; have k4 := h.knock 3 0
  have f1 := h.half 0 0; have f3 := h.half 0 1
  have f4 := h.blind 1 2
  have e1 : (0:ZMod 4)+2 = 2 := by decide
  have e4 : (0:ZMod 4)+1 = 1 := by decide
  have e5 : (1:ZMod 4)+1 = 2 := by decide
  have e6 : (2:ZMod 4)+1 = 3 := by decide
  have e7 : (3:ZMod 4)+1 = 0 := by decide
  simp only [e1,e4,e5,e6,e7,t5,t8,t9] at k1 k2 k3 k4 f1 f3
  exact ⟨k1, f1, fun e => k4 e.symm, k2, f3, k3⟩

/-- **There are just two ways.** What two held rings hold together is the product, or it is the two
agreements, told apart exactly as finely as that and no finer. The way round is not assumed. -/
theorem two_ways {Y : Type*} {R : Knocks → Y} {T : Y → Y} (h : HeldTogether R T) :
    (∀ s t, R s = R t ↔ product s = product t) ∨ (∀ s t, R s = R t ↔ agreements s = agreements t) := by
  obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8,t9,t10⟩ := table (turning_both_over h) h.blind
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := apart h
  rcases which h with ⟨u,v⟩ | ⟨u,v⟩
  · left
    let g : ZMod 4 → Y := fun x => if x = 0 then R (0,0) else if x = 1 then R (0,1) else if x = 2 then R (2,0) else R (1,2)
    have fac : ∀ s, R s = g (product s) := by
      rintro ⟨a,b⟩
      rcases four a with rfl | rfl | rfl | rfl <;> rcases four b with rfl | rfl | rfl | rfl <;>
        first | rfl | exact t1 | exact t2 | exact t5 | exact t6 | exact t7 | exact t8 | exact t9 | exact t10 | exact u | exact v | exact t3.trans u | exact t4.trans v
    have inj : ∀ x y : ZMod 4, g x = g y → x = y := by
      intro x y
      rcases four x with rfl | rfl | rfl | rfl <;> rcases four y with rfl | rfl | rfl | rfl <;> intro e <;>
        first | rfl | exact absurd e a1 | exact absurd e.symm a1 | exact absurd e a2 | exact absurd e.symm a2 | exact absurd e a3 | exact absurd e.symm a3 | exact absurd e a4 | exact absurd e.symm a4 | exact absurd e a5 | exact absurd e.symm a5 | exact absurd e a6 | exact absurd e.symm a6
    intro s t
    exact ⟨fun e => inj _ _ ((fac s).symm.trans (e.trans (fac t))), fun e => (fac s).trans ((congrArg _ e).trans (fac t).symm)⟩
  · right
    let g : Bool × Bool → Y := fun z => if z.1 then (if z.2 then R (0,0) else R (1,2)) else (if z.2 then R (0,1) else R (2,0))
    have fac : ∀ s, R s = g (agreements s) := by
      rintro ⟨a,b⟩
      rcases four a with rfl | rfl | rfl | rfl <;> rcases four b with rfl | rfl | rfl | rfl <;>
        first | rfl | exact t1 | exact t2 | exact t5 | exact t6 | exact t7 | exact t8 | exact t9 | exact t10 | exact u | exact v | exact t3.trans v | exact t4.trans u
    have inj : ∀ x y : Bool × Bool, g x = g y → x = y := by
      rintro ⟨x1,x2⟩ ⟨y1,y2⟩
      cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> intro e <;>
        first | rfl | exact absurd e a1 | exact absurd e.symm a1 | exact absurd e a2 | exact absurd e.symm a2 | exact absurd e a3 | exact absurd e.symm a3 | exact absurd e a4 | exact absurd e.symm a4 | exact absurd e a5 | exact absurd e.symm a5 | exact absurd e a6 | exact absurd e.symm a6
    intro s t
    exact ⟨fun e => inj _ _ ((fac s).symm.trans (e.trans (fac t))), fun e => (fac s).trans ((congrArg _ e).trans (fac t).symm)⟩

/-- **One question tells them apart.** With the two rings alike, turn both once. If that shows, what
the two hold is the product. -/
theorem if_turning_both_shows {Y : Type*} {R : Knocks → Y} {T : Y → Y} (h : HeldTogether R T)
    (shows_ : R (1,1) ≠ R (0,0)) : ∀ s t, R s = R t ↔ product s = product t := by
  rcases two_ways h with e | e
  · exact e
  · exact absurd ((e (1,1) (0,0)).2 (by decide)) shows_

/-- If it does not show, what they hold is the two agreements. -/
theorem if_it_does_not {Y : Type*} {R : Knocks → Y} {T : Y → Y} (h : HeldTogether R T)
    (hidden : R (1,1) = R (0,0)) : ∀ s t, R s = R t ↔ agreements s = agreements t := by
  rcases two_ways h with e | e
  · exact absurd ((e (1,1) (0,0)).1 hidden) (by decide)
  · exact e

/-- P10's second sentence, and record 235's words, on what the two rings hold. -/
theorem a_turn_of_either {Y : Type*} {R : Knocks → Y} {T : Y → Y} (h : HeldTogether R T)
    (shows_ : R (1,1) ≠ R (0,0)) :
    (∀ a b, R (a+1,b) = R (a,b+1)) ∧ (∀ a b, R (a+1,b+1) = R (a+2,b)) := by
  have e := if_turning_both_shows h shows_
  exact ⟨fun a b => (e _ _).2 (by revert a b; decide), fun a b => (e _ _).2 (by revert a b; decide)⟩

/-- **With nothing beside them they hold nothing so.** If turning both once is nothing at all, as it is
for a whole context of held rings, there is no such holding, the product or the other. -/
theorem alone_there_is_none {Y : Type*} {R : Knocks → Y} {T : Y → Y} (h : HeldTogether R T)
    (common : ∀ a b, R (a+1,b+1) = R (a,b)) : False := by
  rcases two_ways h with e | e
  · exact absurd ((e (0+1,0+1) (0,0)).1 (common 0 0)) (by decide)
  · exact absurd ((e (0+1,1+1) (0,1)).1 (common 0 1)) (by decide)

theorem they_are_the_knocks : ∀ a b, joint (a+1,b) = turnFirst (joint (a,b)) ∧
    joint (a,b+1) = turnSecond (joint (a,b)) := by decide

/-- If what they hold of a sum is the sum, then on every joint a turn of either is one and the same,
and exchange changes nothing. Asked on held pairs alone; got on every joint. -/
theorem on_every_joint {G : Type*} [AddCommGroup G] (double : ∀ z : G, z + z = 0 → z = 0)
    (f : (Fin 2 → Fin 2 → ℤ) →+ G) {T : G → G} (h : HeldTogether (fun s => f (joint s)) T)
    (shows_ : f (joint (1,1)) ≠ f (joint (0,0))) :
    (∀ A, f (turnFirst A) = f (turnSecond A)) ∧ (∀ A, f (fun i j => A j i) = f A) := by
  let D : Fin 2 → Fin 2 → ℤ := ![![1,0],![0,1]]
  let J : Fin 2 → Fin 2 → ℤ := ![![0,1],![-1,0]]
  have e := if_turning_both_shows h shows_
  have hD : f D = 0 := by
    apply double
    have k : f (joint (1,3)) = f (joint (0,0)) := (e (1,3) (0,0)).2 (by decide)
    have m : D + D = joint (0,0) - joint (1,3) := by decide
    rw [← map_add, m, map_sub, k, sub_self]
  have hJ : f J = 0 := by
    apply double
    have k : f (joint (0,1)) = f (joint (1,0)) := h.blind 1 0
    have m : J + J = joint (0,1) - joint (1,0) := by decide
    rw [← map_add, m, map_sub, k, sub_self]
  constructor
  · intro A
    have m : turnFirst A = turnSecond A + ((A 0 1 - A 1 0) • D - (A 0 0 + A 1 1) • J) := by
      funext i j
      fin_cases i <;> fin_cases j <;> (simp [turnFirst, turnSecond, D, J]; try ring)
    rw [m, map_add, map_sub, map_zsmul, map_zsmul, hD, hJ]; simp
  · intro A
    have m : (fun i j => A j i) = A - (A 0 1 - A 1 0) • J := by
      funext i j
      fin_cases i <;> (fin_cases j <;> simp [J])
    rw [m, map_sub, map_zsmul, hJ]; simp

theorem the_product_is_one : HeldTogether product (fun z => z + 1) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem the_agreements_are_the_other : HeldTogether agreements (fun z => (!z.2, z.1)) :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem the_corners : HeldTogether (fun s => corners (joint s)) (fun z => (-z.2, z.1)) ∧
    (∀ A, corners (fun i j => A j i) = corners A) ∧ corners (joint (1,1)) = corners (joint (0,0)) ∧
    corners (turnFirst (joint (0,0))) ≠ corners (turnFirst (joint (1,1))) :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, fun _ => rfl, by decide, by decide⟩

/-- The mirror, a turn of the one forward and of the other back, tells which is which. -/
theorem the_mirror_tells_which : ¬ ∀ a b : ZMod 4, (b - a : ZMod 4) = a - b := by decide

theorem without_blind : (∀ a b, ∃ c d, ((withTheSecond (a,b)).1 + 1, (withTheSecond (a,b)).2) = withTheSecond (c,d)) ∧
    (∀ a b, ((withTheSecond (a,b)).1 + 1 + 1, (withTheSecond (a,b)).2) = withTheSecond (a+2,b)) ∧
    (∀ a b, withTheSecond (a+1,b) ≠ withTheSecond (a,b)) ∧ (∀ a b, withTheSecond (a+2,b) ≠ withTheSecond (a,b)) ∧
    withTheSecond (1,1) ≠ withTheSecond (0,0) ∧ withTheSecond (1,0) ≠ withTheSecond (0,1) := by decide

theorem without_stays : (∀ a b, full (b,a) = full (a,b)) ∧
    (∀ a b, halfWay (halfWay (full (a,b), false)) = (full (a+2,b), false)) ∧
    (∀ a b, full (a+1,b) ≠ full (a,b)) ∧ (∀ a b, full (a+2,b) ≠ full (a,b)) ∧ full (1,1) ≠ full (0,0) ∧
    full (1,3) ≠ full (0,0) := by decide

/-- Without `twice`: the same six readings, with a step that stands still. -/
theorem without_twice : (∀ a b, full (b,a) = full (a,b)) ∧ (∀ a b, ∃ c d, id (full (a,b)) = full (c,d)) ∧
    (∀ a b, full (a+1,b) ≠ full (a,b)) ∧ (∀ a b, full (a+2,b) ≠ full (a,b)) ∧ full (1,1) ≠ full (0,0) ∧
    full (1,3) ≠ full (0,0) := by decide

theorem without_knock : (∀ a b, missesAKnock (b,a) = missesAKnock (a,b)) ∧
    (∀ a b, ∃ c d, missesAKnock (a,b) + 1 = missesAKnock (c,d)) ∧
    (∀ a b, missesAKnock (a,b) + 1 + 1 = missesAKnock (a+2,b)) ∧
    (∀ a b, missesAKnock (a+2,b) ≠ missesAKnock (a,b)) ∧ missesAKnock (1,1) ≠ missesAKnock (0,0) ∧
    missesAKnock (1,3) ≠ missesAKnock (0,0) := by decide

theorem without_half : (∀ a b, goesDark (b,a) = goesDark (a,b)) ∧
    (∀ a b, ∃ c d, (goesDark (a,b)).map (· + 1) = goesDark (c,d)) ∧
    (∀ a b, ((goesDark (a,b)).map (· + 1)).map (· + 1) = goesDark (a+2,b)) ∧
    (∀ a b, goesDark (a+1,b) ≠ goesDark (a,b)) ∧ goesDark (1,1) ≠ goesDark (0,0) ∧
    goesDark (1,3) ≠ goesDark (0,0) := by decide

end APFSib.WaysToHoldTogether
