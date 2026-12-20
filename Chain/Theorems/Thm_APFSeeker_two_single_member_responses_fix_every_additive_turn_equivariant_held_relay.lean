/-
APF Foundation Ledger — private research, Seeker 230
name: APFSeeker_two_single_member_responses_fix_every_additive_turn_equivariant_held_relay
title: Under list additivity and common knock covariance two single-ring answers are necessary and sufficient for the native relay
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 and 564, APFOccupant.AnyRings, APFSib.Links and Seeker 228.
statement: Under list additivity and common knock covariance two single-ring answers are necessary and sufficient for the native relay. The links and product preparations are supplied.
note: No lane. No claim that the ring families are installed, that the stored marks supply them or that a counted premise is discharged.
-/
import Theorems.Thm_APFSeeker_the_relay_and_each_direction_of_a_common_link_act_on_held_families
import Theorems.Thm_APFOne_Sibs_hand_through_any_links_every_one_of_the_worlds_own_steps_goes_with_the_common_knock_so_a_ways_carrying_goes_with_the_knock_and_not_its_reverse_and_adds

set_option autoImplicit false

namespace Seeker.Held230

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.Quarter

open APFOccupant.HeldRing

private theorem oneOrbit (P : Beads → Prop) (z : {s : APFPaper5.K1.SideAndRing.St // held s})
    (h : z.val = H3) (base : P [z]) (step : ∀ a, P a → P (turn a)) :
    ∀ w : {s : APFPaper5.K1.SideAndRing.St // held s}, P [w] := by
  let f := fun a : {s : APFPaper5.K1.SideAndRing.St // held s} =>
    (⟨knock a.val,
      (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter
        a.val a.property).1⟩ : {s : APFPaper5.K1.SideAndRing.St // held s})
  have p : P [f z] := step _ base
  have q : P [f (f z)] := step _ p
  have r : P [f (f (f z))] := step _ q
  have a : (f z).val = H1 := by
    change knock z.val = _
    rw [h]
    exact (same_iff _ _).mp (by decide)
  have b : (f (f z)).val = H4 := by
    change knock (f z).val = _
    rw [a]
    exact (same_iff _ _).mp (by decide)
  have c : (f (f (f z))).val = H2 := by
    change knock (f (f z)).val = _
    rw [b]
    exact (same_iff _ _).mp (by decide)
  intro w
  rcases (held_iff _).mp w.property with e|e|e|e
  · rwa [show w = f z from Subtype.ext (e.trans a.symm)]
  · rwa [show w = f (f (f z)) from Subtype.ext (e.trans c.symm)]
  · rwa [show w = z from Subtype.ext (e.trans h.symm)]
  · rwa [show w = f (f z) from Subtype.ext (e.trans b.symm)]

theorem calibrationIff (R : Cell → Num4)
    (add : ∀ a b c d : Beads, R (a ++ c,b ++ d) = nadd (R (a,b)) (R (c,d)))
    (cov : ∀ x, R (spin x) = iTurn (R x))
    (z : {s : APFPaper5.K1.SideAndRing.St // held s}) (hz : z.val = H3) :
    (∀ x, R x = MarkWorld.relay (view x)) ↔
      R ([z],[]) = ⟨1,1,1,1⟩ ∧ R ([],[z]) = ⟨-1,1,1,-1⟩ := by
  have h1 : number [z] = ⟨1,1⟩ := by
    rw [number, show family [z] = [fun _ => H3] by simp [family,hz]]
    decide
  have h0 : number [] = 0 := by decide
  have testA : MarkWorld.relay (view ([z],[])) = ⟨1,1,1,1⟩ := by
    rw [view,h1,h0]
    decide
  have testB : MarkWorld.relay (view ([],[z])) = ⟨-1,1,1,-1⟩ := by
    rw [view,h1,h0]
    decide
  rw [← testA,← testB]
  constructor
  · exact fun h => ⟨h _,h _⟩
  rintro ⟨ha,hb⟩
  let P := fun x : Cell => R x = MarkWorld.relay (view x)
  have together (a b c d : Beads) (u : P (a,b)) (v : P (c,d)) : P (a ++ c,b ++ d) := by
    unfold P at *
    rw [add,u,v]
    simp only [nadd, MarkWorld.relay, view, appendNumber, Zsqrtd.re_add, Zsqrtd.im_add]
    apply Num4.ext <;> dsimp <;> omega
  have rotate (x : Cell) (u : P x) : P (spin x) := by
    unfold P at *
    rw [cov,u,spinView,APFOne.AWaysCarrying.relay_iTurn]
  have zero : P ([],[]) := by
    have k : R ([],[]) = nadd (R ([],[])) (R ([],[])) := add [] [] [] []
    unfold P
    generalize R ([],[]) = y at *
    rcases y with ⟨r,x,y,w⟩
    simp [nadd,Num4.mk.injEq] at k
    rw [view,h0]
    apply Num4.ext <;> simp [MarkWorld.relay] <;> omega
  have left (a : Beads) : P (a,[]) := by
    induction a with
    | nil => exact zero
    | cons w a ih =>
      have p := oneOrbit (fun t => P (t,[])) z hz ha (fun t => rotate (t,[])) w
      exact together [w] [] a [] p ih
  have right (b : Beads) : P ([],b) := by
    induction b with
    | nil => exact zero
    | cons w b ih =>
      have p := oneOrbit (fun t => P ([],t)) z hz hb (fun t => rotate ([],t)) w
      exact together [] [w] [] b p ih
  rintro ⟨a,b⟩
  have e : P (a,b) := by
    simpa only [List.append_nil,List.nil_append] using together a [] [] b (left a) (right b)
  exact e

end Seeker.Held230
