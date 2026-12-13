/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 157
name: APFSeeker_the_relay_statements_for_native_relay_on_a_fixed_flight
title: Relay in the native relay on a fixed flight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 157, Relay157.lean and its original source and build records.
statement: The source intervention and copy preserve the field of the original served room.
-/
import Definitions.Def_APFSeeker_TheRelayForNativeRelayOnAFixedFlight

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFOne APFOne.OccupiedFlight APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFMark.Inside (twoModulators sideAt drawCell marksAt)

open Seeker.Dispatch (Room keys)

open Seeker.TwoHomes145 (remote extra again)

open Seeker.Trial150 (launch Complete LocalWord)

open Seeker.Signal152 (loaded delivered before)

open Seeker.NativeFlight134 (flight endRoom)

open Seeker.Pair083 (named83)

namespace Seeker.Relay157

/-- The source intervention and copy preserve the field of the original served room. -/
theorem sourceField (n : Fin 4) (t : Bool) :
    (delivered n t).1.2 = Field134.input 0 (-4) 0 4 := by
  change (before n t).1.2 = _
  rw [FarSignal152.launchGrid]
  funext p q
  by_cases h : p = site ∧ q = site
  · obtain ⟨rfl,rfl⟩ := h
    rfl
  · change CornerScalar.joint (0,-4) (TwoWaysGrid.onlyAtJ site site TwoWays.singlet p q) = _
    simp only [Field134.input,TwoWaysGrid.onlyAtJ,if_neg h]
    rfl

theorem field (n : Fin 4) (t : Bool) :
    (arrived n t).1.2 = Field134.out (Field134.input 0 (-4) 0 4) :=
  (PhaseTest134.reachedField _).trans (congrArg Field134.out (sourceField n t))

theorem ports (n : Fin 4) (t : Bool) :
    Field134.port (arrived n t).1.2 = (0,-256) ∧
    Field134.portI (arrived n t).1.2 = (0,-512) := by
  rw [field]
  exact Field134.twoPorts 0 (-4) 0 4

theorem remoteColumns :
    Field134.flight 12 (Field134.basis true) remote = ⟨0,0,8,0⟩ ∧
    Field134.flight 12 (Field134.basis false) remote = ⟨8,0,0,0⟩ := by
  constructor <;> decide +kernel

theorem remoteJoint (n : Fin 4) (t : Bool) :
    (arrived n t).1.2 remote remote = (⟨0,0,0,256⟩,⟨0,-256,0,0⟩) := by
  rw [field,Field134.transported]
  simp only [Field134.plus,TwoWaysGrid.pairF,Field134.scale,remoteColumns.1,remoteColumns.2]
  rfl

theorem ready (n : Fin 4) (t : Bool) : runs (writer remote) (arrived n t) := by
  change TwoWaysGrid.gainPair false ((arrived n t).1.2 remote remote) ≠ _
  rw [remoteJoint]
  decide

theorem continued (C : NNReal) (hr : Respects C) (b : Bool) (s : Room) (v : LocalWord)
    (old : Complete C hr b v s) :
    Complete C hr b (v.append flight) (endRoom s) := by
  apply Trial152.appendPaid C hr b _ _ _ _ old (NativeFlight134.execute s)
  · rw [NativeFlight134.freeFlight]
    exact Finset.empty_subset _
  · exact NativeFlight134.fullTask C hr false 4 _ (NativeFlight134.fullTask C hr true 4 _ old.2.2.1)

theorem register (C : NNReal) (hr : Respects C) (b : Bool) (v : LocalWord) (s : Room)
    (old : Complete C hr b v s) (home : s.1.1 (pairKey site) = true)
    (ok : runs (writer remote) s) :
    FarSignal152.Receipt C hr b (v.append Receiver153.listen) (finish s) := by
  have far : (finish s).1.1 (pairKey remote) = true := rfl
  have near : (finish s).1.1 (pairKey site) = true := home
  have own (i : Fin 2) : value ((finish s).2.1 i) = true := by
    change value (drawCell twoModulators.dims (act (writer remote) s).2
      (.beside (embed (marksAt twoModulators Finset.univ i)) (.var i.val))) = true
    rw [show marksAt twoModulators Finset.univ i = marked by
      unfold marksAt APFMark.Listed.marksAt
      exact if_pos (Finset.mem_univ _)]
    rfl
  have made : Executes step (writeServe remote) s (finish s) :=
    ⟨_,⟨ok,rfl⟩,(ServingMotion.executes_iff remote _ _).2 ⟨far,rfl⟩⟩
  have readBoth : Executes step again (finish s) (finish s) :=
    (executes_append step _ _ _ _).mpr ⟨_,TwoHomes145.reread remote _ far,TwoHomes145.reread site _ near⟩
  have go := (executes_append step v Receiver153.listen _ _).mpr
    ⟨_,old.1,(executes_append step _ _ _ _).mpr ⟨_,made,readBoth⟩⟩
  have bill : charge (v.append Receiver153.listen) = insert extra keys := by
    rw [charge_append,old.2.2.2.1,Receiver153.paid]
  refine ⟨go,?_,?_,bill,?_,?_⟩
  · change ((∃ y, Executes step _ _ y) ∧ calibration gTwo (charge _) ≤ _) ↔ _
    rw [bill,TwoHomes145.size,and_iff_right ⟨_,go⟩]
  · intro p hp d hd
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hd
    change a.val (finish s) = true
    rcases Finset.mem_insert.mp ha with e | member
    · subst a
      rcases hp with rfl | rfl
      · exact near
      · exact far
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
      change sideAt twoModulators.dims twoModulators.content i (finish s).2 = true
      unfold sideAt
      rw [show value ((finish s).2.1 i) = true from own i,Bool.true_or]
  · intro ε
    change ε * calibration gTwo (charge _) = _
    rw [bill,TwoHomes145.size,mul_comm]
  · intro g tail
    simpa only [bill] using Close124.fitsAfter C _ go tail

theorem homeFresh (n : Fin 4) (t : Bool) :
    (arrived n t).1.1 (pairKey site) = true ∧ (arrived n t).1.1 (pairKey remote) = false := by
  change (before n t).1.1 (pairKey site) = true ∧ (before n t).1.1 (pairKey remote) = false
  rw [FarSignal152.launchGrid]
  exact ⟨rfl,rfl⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ ∃ n : Fin 4, ∀ t : Bool,
      (∀ i, value ((delivered n t).2.2 (Timed150.j 1 i)) = Interface149.eight (Signal152.phase t) i) ∧
      Complete C hr b ((loaded n t).append flight) (arrived n t) ∧
      FarSignal152.Receipt C hr b (((loaded n t).append flight).append Receiver153.listen)
        (finish (arrived n t)) := by
  obtain ⟨orig,n,_,_,arms⟩ := Signal152.named C hc hr b
  refine ⟨orig,n,fun t => ?_⟩
  have go := continued C hr b _ _ (arms t).2.1
  exact ⟨(arms t).2.2.1,go,register C hr b _ _ go (homeFresh n t).1 (ready n t)⟩

end Seeker.Relay157
