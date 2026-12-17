/-
APF Foundation Ledger — private research, Seeker 205
name: APFSeeker_the_joint_making_creates_a_field_that_cannot_be_a_product_of_two_single_fields
title: Before the joint writer the field is a product and neither the written field nor its return can be a product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 204, Paper 6 two-way rule, the original aligned service and Sib's relay split.
statement: Before the joint writer the field is a product and neither the written field nor its return can be a product. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_four_common_first_ticks_put_both_incoming_terms_at_the_joint_writer
import Theorems.Thm_APFSeeker_the_same_two_steps_in_each_way_send_the_difference_back_to_the_hub

set_option autoImplicit false

namespace Seeker.Joint205

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204

open Joint203 (quiet nextQuiet beginOne blank)
open APFPaper6.TwoWaysGrid (the_rule_for_the_first_way_carries_a_pair_as_a_pair
  the_rule_for_the_second_way_carries_a_pair_as_a_pair)

theorem keepQuiet (p : V3) {F : JField} (h : quiet F) : quiet (madeF false p false F) := by
  intro a b
  simp only [madeF,TwoWaysGrid.madeSecondF,TwoWays.gainSecond,h a p]
  split <;> rfl

theorem rowZero (b : Option Bool) : quiet (wave b) := by
  have a : quiet (tickSecond 1 again) := Joint203.flightQuiet 1
  have z : quiet started := nextQuiet (nextQuiet (keepQuiet Joint203.spot a) 2) 0
  have p : quiet atFive := nextQuiet (nextQuiet z 1) 2
  have u : quiet (atSix false) := nextQuiet p 0
  have v : quiet (atSix true) := nextQuiet (keepQuiet fifthPlace p) 0
  have w : quiet (madePairF hub false (atSix false)) := by
    intro i j
    simp only [madePairF,onlyAtJ,gainPair,u hub hub]
    split <;> rfl
  rcases b with _|(_|_)
  · exact nextQuiet (nextQuiet (nextQuiet u 1) 2) 0
  · exact nextQuiet (nextQuiet (nextQuiet w 1) 2) 0
  · exact nextQuiet (nextQuiet (nextQuiet v 1) 2) 0

theorem beforePair (b : Option Bool) :
    wave b = pairF beginOne (fun q => (wave b hub q).1) := by
  funext p q
  by_cases h : p = hub
  · subst p
    apply Prod.ext
    · simp [pairF,beginOne,MarkGrid.onlyAt,TwoWays.pairOf,TwoWays.cmul]
    · rw [rowZero b hub q]
      simp [pairF,beginOne,MarkGrid.onlyAt,TwoWays.pairOf,TwoWays.cmul,Joint203.blank]
  · rw [offHub b h]
    simp [pairF,beginOne,MarkGrid.onlyAt,h,TwoWays.pairOf,TwoWays.cmul,zeroJ]

theorem beforeWriter (b : Option Bool) : ∃ f g, bring (wave b) = pairF f g := by
  rw [beforePair b]
  unfold bring left
  rw [the_rule_for_the_second_way_carries_a_pair_as_a_pair,
    the_rule_for_the_first_way_carries_a_pair_as_a_pair,
    the_rule_for_the_first_way_carries_a_pair_as_a_pair,
    the_rule_for_the_first_way_carries_a_pair_as_a_pair,
    the_rule_for_the_first_way_carries_a_pair_as_a_pair]
  exact ⟨_,_,rfl⟩

theorem pointMinor (f g : V3 → Num4) (p : V3) :
    let a := (pairF f g p p).1
    let b := (pairF f g p p).2
    a.r*b.y - a.x*b.z - (a.y*b.r - a.z*b.x) = 0 := by
  simp only [pairF,TwoWays.pairOf,TwoWays.cmul]
  ring

theorem writtenNotPair (b : Option Bool) (f g : V3 → Num4) :
    kept (near b) ≠ pairF f g := by
  intro e
  have h := pointMinor f g middle
  rw [← e] at h
  rcases b with _|(_|_) <;> exact absurd h (by decide +kernel)

theorem spatialMinor (f g : V3 → Num4) (p q : V3) :
    let a := (pairF f g p p).1
    let b := (pairF f g p q).1
    let c := (pairF f g q p).1
    let d := (pairF f g q q).1
    a.r*d.r - a.x*d.x - (b.r*c.r - b.x*c.x) = 0 := by
  simp only [pairF,TwoWays.pairOf,TwoWays.cmul]
  ring

theorem returnedNotPair (b : Option Bool) (f g : V3 → Num4) :
    (finishAt (near b)).1.2 ≠ pairF f g := by
  intro e
  change returned (near b) = pairF f g at e
  have h := spatialMinor f g hub ⟨1,1,-1⟩
  obtain ⟨u,v,w,t⟩ := returnedSquare b
  rw [← e,u,v,w,t] at h
  rcases b with _|(_|_) <;> exact absurd h (by decide +kernel)

end Seeker.Joint205
