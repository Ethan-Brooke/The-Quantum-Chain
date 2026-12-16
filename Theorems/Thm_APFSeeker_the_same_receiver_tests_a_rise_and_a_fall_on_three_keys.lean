/-
APF Foundation Ledger — private research, Seeker 185
name: APFSeeker_the_same_receiver_tests_a_rise_and_a_fall_on_three_keys
title: A rise and fall on the same receiver are tested at three and four on the original three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original named B06 launch, phase selection from pass 150 and the actual native cuts in this packet.
statement: One count before both launches. Each monitored leg reaches the unmonitored endpoint, all update cuts preserve the task, the two arrivals agree at every time and the full prefix receipts include both suffix guards.
-/
import Theorems.Thm_APFSeeker_the_native_knock_first_settles_at_four_and_tests_its_last_change
import Theorems.Thm_APFSeeker_preparing_the_knock_and_extending_its_history_keep_the_whole_three_key_union

set_option autoImplicit false

namespace Seeker.Time185
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open APFOne.TurnWriter
open Seeker.Pair083 (named83)

/-- Each complete third-cut prefix carries the same admission and budget as the whole leg. -/
theorem checkedLeg (C : NNReal) (hr : Respects C) (b : Bool) (k : Fin 2) (p : Phase)
    (s : Room) (w : LocalWord) (hw : Complete C hr b w s)
    (hs : s.2.1 0 = scratch) (own : ∀ i, value (s.2.1 i) = true) (hp : atPhase k s p) :
    Tested k s p ∧
    (∀ t, satisfies C hr (cut k s t)) ∧
    Complete C hr b ((w.append (third k)).append (ask k p (input p))) (cut k s 3) ∧
    Complete C hr b (w.append (leg k p)) (after k s) := by
  have proof := tested k s p hp hs
  obtain ⟨_,g,read3,_,_,_,_,go,endEq,_⟩ := proof
  have tasks := fun t => Trace150.cutTask C hr k s t own hw.2.2.1
  have beforeRead := addRun C hr b _ _ _ _ hw g (thirdCost k) (tasks 3)
  refine ⟨tested k s p hp hs,tasks,?_,?_⟩
  · exact Result150.appendIdentityRead C hr b _ _ _ beforeRead read3 (Tap150.calibratedCost _ _ _)
  · exact addRun C hr b _ _ _ _ hw go (legCost k p) (endEq ▸ tasks 4 : satisfies C hr (after k s))

/-- Two successive monitored knocks on one served receiver. The second starts at the
    literal endpoint of the first. The initial choice of n is independent of the launch bit. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Fin 2) :
    ∃ n : Fin 4, ∀ b : Bool,
      let s := reached k n.val home
      let m := after k s
      let u := (startLeg k n.val).append (leg k 0)
      HeldGrid138.OriginalRun C hr b k ∧
      Complete C hr b (startLeg k n.val) s ∧
      Tested k s 0 ∧ Tested k m 1 ∧
      (∀ t, satisfies C hr (cut k s t) ∧ satisfies C hr (cut k m t)) ∧
      (∀ t, (resting k s t ↔ resting k m t) ∧ (resting k s t ↔ 4 ≤ t)) ∧
      Complete C hr b (((startLeg k n.val).append (third k)).append (ask k 0 false)) (cut k s 3) ∧
      Complete C hr b u m ∧
      Complete C hr b ((u.append (third k)).append (ask k 1 true)) (cut k m 3) ∧
      Complete C hr b (pairTrial k n.val) (after k m) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hh⟩ := Domain089.namedFirst89 C hc hr false
  obtain ⟨n,hp⟩ := Prepare150.phaseZero k home (hh k)
  refine ⟨n,?_⟩
  intro b
  let s := reached k n.val home
  have hw := beforeTests C hc hr b k n.val
  have hs := namedScratch k n.val
  have h0 := drawn k n.val
  obtain ⟨x,tx,qx,hx⟩ := checkedLeg C hr b k 0 s _ hw hs h0 hp
  have hp1 : atPhase k (after k s) 1 := Prepare150.advance k s 0 hp
  have hs1 : (after k s).2.1 0 = scratch := by rw [Prepare150.ownAfter]; exact hs
  have h1 : ∀ i, value ((after k s).2.1 i) = true := by
    rw [Prepare150.ownAfter]
    exact h0
  obtain ⟨y,ty,qy,hy⟩ := checkedLeg C hr b k 1 (after k s) _ hx hs1 h1 hp1
  refine ⟨(HeldGrid138.named C hc hr b k).1,hw,x,y,fun t => ⟨tx t,ty t⟩,?_,qx,hx,qy,hy⟩
  intro t
  have a := firstHeld k s 0 hp t
  have d := firstHeld k (after k s) 1 hp1 t
  exact ⟨a.trans d.symm,a⟩

end Seeker.Time185
