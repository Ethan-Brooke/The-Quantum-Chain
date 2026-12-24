/-
name: APFVoid_If_the_same_pairs_are_met_whatever_the_phases_then_the_three_cancellations_hold_exactly_when_all_four_pairs_are_met_equally_often_and_an_answer_not_nought_shuts_out_never
title: If the same pairs are met whatever the phases then the three cancellations hold exactly when all four pairs are met equally often, and an answer not nought shuts out never
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 realizes, size, balanced, forced, twice, repeatTest, samePrice: twice round costs the same and cancels as well.
note: That the same pairs are met whatever the phases is a premise. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheAnswerOfARunAtOneOfTheFourSettingsAndTwoFullRounds
import Theorems.Thm_APFVoid_Meeting_only_the_two_straight_pairs_each_twice_gives_an_answer_that_every_member_changes_when_it_is_reversed_and_still_leaves_the_two_crossed_pairs_unmet
import Definitions.Def_APFVoid_ARunThroughAListOfPairsToTheEndAndTheTwoStraightPairsTwice

set_option autoImplicit false

noncomputable section

namespace Astra.Rounds096

open APFPaper1.Continuation APFOne

open FourChecks096 (Site Trace a b c d mark allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family measured unit)

open Diagonal096 (slots finished)

open EmissionMultiplicity (source)

theorem realizes (C : NNReal) (t : Trace) (i : Site) : test C t i=mark C t i := by
  have k : slots t [0,if i.1 then 2 else 0] [0,if i.2 then 2 else 0]=
      FourChecks096.slots t (FourChecks096.reverseAt i) := by
    unfold slots FourChecks096.slots
    apply List.map_congr_left
    rintro ⟨x,y⟩ _
    rcases i with ⟨l,r⟩
    cases x <;> cases y <;> cases l <;> cases r <;> rfl
  rw [test,k]; rfl

variable (C : NNReal) (ok : 4≤cap C gTwo)

include ok

theorem size (t : Trace) : test C t a=t.length := by
  rw [realizes]
  induction t with
  | nil =>
    rw [FourChecks096.mark,FourChecks096.shot,JointReading096.decoded C ok]
    rfl
  | cons i t ih =>
    have one : answer (FourChecks096.reverseAt a i)=1 := by
      rcases i with ⟨x,y⟩
      cases x <;> cases y <;> decide +kernel
    unfold mark at *
    rw [FourChecks096.head C ok,one,ih,List.length_cons]
    omega

/-- Cancellation in just three settings enforces the same count everywhere.
    No calibration of the size, payment assumption per contact or additivity axiom
    occurs in the forward inference. -/
theorem balanced (t : Trace) :
    (test C t b=0 ∧ test C t c=0 ∧ test C t d=0) ↔
      ∃ n : ℕ, t.length=4*n ∧ ∀ i : Site, t.count i=n := by
  have k := FourChecks096.table C ok t
  dsimp only at k
  have e := size C ok t
  simp only [realizes] at e ⊢
  constructor
  · rintro ⟨x,y,z⟩
    refine ⟨t.count a, by omega, ?_⟩
    rintro ⟨l,r⟩
    cases l <;> cases r
    · exact rfl
    · change t.count b=t.count a; omega
    · change t.count c=t.count a; omega
    · change t.count d=t.count a; omega
  · rintro ⟨n,_,h⟩
    rw [h a,h b,h c,h d] at k
    omega

theorem forced (t : Trace) (nonzero : test C t a≠0) (short : t.length≤4)
    (r : test C t b=0 ∧ test C t c=0 ∧ test C t d=0) : allOnce t := by
  obtain ⟨n,h,k⟩ := (balanced C ok t).mp r
  rw [size C ok] at nonzero
  have m : n=1 := by omega
  exact fun i => (k i).trans m

theorem twice (x y z w : Phase) :
    measured C (slots two [x,y] [z,w]) = 2 * Once096.reading [x,y] [z,w] C := by
  have k : slots two [x,y] [z,w]=
    [some (x,z),some (x,w),some (y,z),some (y,w),some (x,z),some (x,w),some (y,z),some (y,w)] := rfl
  rw [k,JointReading096.decoded C ok,Once096.measured _ _ (by simp) (by simp),
    JointReading096.pairs C ok]
  simp [unit,JointReading096.score]
  ring

theorem repeatTest (x y z : Phase) :
    measured C (slots two [x,x+2] [y,z])=0 ∧
    measured C (slots two [y,z] [x,x+2])=0 ∧ test C two a=8 ∧ ¬allOnce two := by
  have r := ContactTests096.cancel C ok x [y,z] (by simp)
  rw [twice C ok,twice C ok,r.1,r.2.1,size C ok]
  refine ⟨by norm_num, by norm_num,by norm_num [two],fun h => ?_⟩
  have no : two.count a≠1 := by decide +kernel
  exact no (h a)

omit ok in
theorem samePrice (t : Trace) (l r : Family) :
    InClass C gTwo source ⟨gTwo,finished t l r⟩ ↔
      InClass C gTwo source ⟨gTwo,finished two l r⟩ := by
  rw [Diagonal096.paid,Diagonal096.paid]

end Astra.Rounds096
