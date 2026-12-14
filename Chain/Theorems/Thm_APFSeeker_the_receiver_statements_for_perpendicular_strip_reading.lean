/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_the_receiver_statements_for_perpendicular_strip_reading
title: Receiver in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, Receiver148.lean and its original source and build records.
statement: Establishes receiver results for perpendicular strip reading, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheReceiverForPerpendicularStripReading

set_option autoImplicit false

namespace Seeker.Receiver148

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open Trial142 (context tick flight reached uniqueEnd)

open APFOne.TicksBeforePair (site)

theorem propagation (s : StQ (context 8)) : Executes stepQO leg s (propagate s) := by
  exact ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem reaches (s : StQ gTwo) (opens : runsQO pick (reached 8 s)) :
    Executes stepQO toCut s (cut s) := by
  exact (executes_append stepQO _ _ _ _).mpr
    ⟨_,Trial142.flightRun 8 s, _,⟨opens,rfl⟩,propagation _⟩

theorem closing (s : StQ (context 13)) (z : StQ gTwo) :
    Executes stepQO close s z ↔ runsQO make s ∧ z = last s := by
  constructor
  · rintro ⟨_,⟨opened,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    exact ⟨opened,rfl⟩
  · rintro ⟨opened,rfl⟩
    have lit : runsQO read (actQO make s) := by
      change Function.update s.1.1.1 detectorKey true detectorKey = true
      exact Function.update_self ..
    exact ⟨_,⟨opened,rfl⟩,_,⟨lit,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem observed (s : StQ gTwo) (opens : runsQO pick (reached 8 s)) (z : StQ gTwo) :
    Executes stepQO scan s z ↔ runsQO make (cut s) ∧ z = finish s := by
  rw [scan,executes_append]
  constructor
  · rintro ⟨v,hv,tail⟩
    have eq := uniqueEnd _ hv (reaches s opens)
    subst v
    exact (closing _ _).mp tail
  · intro h
    exact ⟨_,reaches s opens,(closing _ _).mpr h⟩

theorem fresh : pickupAddr ∉ Dispatch.keys ∧ detectorAddr ∉ insert pickupAddr Dispatch.keys := by
  rw [show Dispatch.keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  simp [pickupAddr,detectorAddr,pickupKey,detectorKey,detector,pickup,inlE,inrE,
    TiedGrid.pairRec,TiedGrid.wayRec,TwoWaysGrid.recAt]

theorem costs :
    calibration gTwo (insert pickupAddr Dispatch.keys) = 4 ∧ calibration gTwo paid = 5 := by
  have old := ServingMotion.exact_bill site
  change (Dispatch.keys.card : NNReal) = 3 at old
  change ((insert pickupAddr Dispatch.keys).card : NNReal) = 4 ∧
    ((insert detectorAddr (insert pickupAddr Dispatch.keys)).card : NNReal) = 5
  rw [Finset.card_insert_of_notMem fresh.2, Finset.card_insert_of_notMem fresh.1]
  push_cast
  rw [old]
  norm_num

theorem charges :
    charge toCut = {pickupAddr} ∧ charge scan = {detectorAddr,pickupAddr} := by
  have a : charge toCut = {pickupAddr} := by
    rw [toCut,charge_append,Trial142.flightCharge]
    simp [leg,Word.single,tick,pick,charge,keptByFragments,keptFrag,TiedGrid.kf,pickupAddr,pickupKey,inlE,context]
  refine ⟨a,?_⟩
  rw [scan,charge_append,a]
  simp [close,Word.single,tick,make,read,charge,keptByFragments,keptFrag,TiedGrid.kf,detectorAddr,detectorKey,inlE,context]
  exact Finset.pair_comm _ _

theorem atCut (s : StQ gTwo) :
    (cut s).1.1.1 = Function.update s.1.1.1 pickupKey true ∧ (cut s).2 = s.2 := by
  have moved (u : StQ (context 8)) :
      (propagate (actQO pick u)).1.1.1 = Function.update u.1.1.1 pickupKey true ∧
      (propagate (actQO pick u)).2 = u.2 := ⟨rfl,rfl⟩
  obtain ⟨book, marks,_⟩ := Trial142.carried 8 s
  obtain ⟨first, second⟩ := moved (reached 8 s)
  exact ⟨first.trans (congrArg (fun f => Function.update f pickupKey true) book),second.trans marks⟩

theorem atFinish (s : StQ gTwo) :
    (finish s).1.1.1 = Function.update (Function.update s.1.1.1 pickupKey true) detectorKey true ∧
    (finish s).2 = s.2 := by
  have moved (u : StQ (context 13)) :
      (last u).1.1.1 = Function.update u.1.1.1 detectorKey true ∧ (last u).2 = u.2 := ⟨rfl,rfl⟩
  obtain ⟨first, second⟩ := moved (cut s)
  exact ⟨first.trans (congrArg (fun f => Function.update f detectorKey true) (atCut s).1),second.trans (atCut s).2⟩

theorem retained (s : StQ gTwo) :
    (finish s).1.1.1 pickupKey = true ∧ (finish s).1.1.1 detectorKey = true := by
  have ne : pickupKey ≠ detectorKey := by decide
  rw [(atFinish s).1,Function.update_of_ne ne,Function.update_self,Function.update_self]
  exact ⟨rfl,rfl⟩

theorem task (C : NNReal) (hr : Respects C) (s : StQ gTwo)
    (before : Return.satisfies C hr (s.1.1,s.2)) :
    Return.satisfies C hr ((finish s).1.1,(finish s).2) := by
  intro t ht
  have required := before t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (s.1.1,s.2) = true at required
  change d.val _ = true
  rcases Finset.mem_insert.mp hd with eq | rest
  · subst d
    change (finish s).1.1.1 (TiedGrid.pairRec (0,0) site false) = true
    rw [(atFinish s).1,Function.update_of_ne (by simp [detectorKey,TiedGrid.pairRec,TiedGrid.wayRec]),
      Function.update_of_ne (by simp [pickupKey,TiedGrid.pairRec,TiedGrid.wayRec])]
    exact required
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp rest
    change APFMark.Inside.sideAt _ _ j (finish s).2 = true
    rw [(atFinish s).2]
    exact required

end Seeker.Receiver148
