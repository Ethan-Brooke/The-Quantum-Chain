/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_raw_frontier_level_is_thirty_two_on_the_named_live_fourth_address
title: The unnormalized reading at a live fourth-address frontier cell is thirty-two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The named original serving finish, the native last-tick support bound and the four-corner K2 score.
status: Either named onward flight after the original service, at its maximal height and a live pair of positions.
statement: The repeated extreme arrival preserves its original four nonzero real units on each of the two selected components. Its raw score is exactly thirty-two.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_incoming_frontier_level_of_the_native_fourth_address_effect_is_one
import Theorems.Thm_APFSeeker_the_fourth_address_effect_reads_the_native_four_corner_field_in_the_chain_score

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 secondOpen)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ)
open APFPaper6.MarkGrid (behind)
open APFOne.TicksBeforePair (site)
open Seeker.Coupling (height neighbors)
open Seeker.Radius102 (bounded reached elapsed phaseTicks height102 front)
open Seeker.Lineage092 (served92)
open Seeker.Orbit101 (room101 roomSucc101)
open Seeker.Reuse116 (finish depth)
open Seeker.Order102 (previous102)
open Seeker.Derivation (flatFinish zeroGain)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room)
open APFOccupant.RingWords (toCN)

namespace Seeker.Field121

private theorem frontFixed (j : Joint2) : front (front j) = front j := by
  simp [front,MarkWorld.relay]

private theorem stepValues (F : JField) (h : ℤ) (boundedF : bounded F h) (k : Fin 3)
    (j : Joint2) (prior : ∀ p q, height q = h → front (F p q) = j ∨ front (F p q) = zeroJ) :
    ∀ p q, height q = h+1 →
      front (tickSecond k F p q) = j ∨ front (tickSecond k F p q) = zeroJ := by
  intro p q edge
  rw [frontierTick F h boundedF k p q edge,frontFixed]
  exact prior _ _ (by rw [(neighbors q k).1,edge]; omega)

/-- The named launch supplies only one nonzero positive-front value at every complete outward depth. -/
private theorem heightValues (C : NNReal) (hr : Respects C) (base : Room) (m : Memory)
    (hy : flatFinish m ∈ served92 C hr base) (n : ℕ) :
    ∀ p q, height q = 3*(n : ℤ) →
      front ((room101 n (flatFinish m)).1.2 p q) = (⟨4,0,0,0⟩,⟨0,4,0,0⟩) ∨
      front ((room101 n (flatFinish m)).1.2 p q) = zeroJ := by
  induction n with
  | zero =>
    intro p q _
    change (front (CornerScalar.joint zeroGain (onlyAtJ site site TwoWays.singlet p q)) = _ ∨ _)
    by_cases loc : p = site ∧ q = site
    · left
      rw [onlyAtJ,if_pos loc]
      rfl
    · right
      change front (CornerScalar.joint zeroGain (onlyAtJ site site TwoWays.singlet p q)) = zeroJ
      rw [onlyAtJ,if_neg loc]
      rfl
  | succ n ih =>
    let F := (room101 n (flatFinish m)).1.2
    let h := 3*(n : ℤ)
    have b0 : bounded F h := by
      have bound := (height102 C hr base _ hy n .first).1.1
      change bounded F (elapsed n .first) at bound
      simpa [h,elapsed,phaseTicks] using bound
    have b1 : bounded (tickSecond 1 F) (h+1) := by
      have bound := (height102 C hr base _ hy n .second).1.1
      change bounded (tickSecond 1 F) (elapsed n .second) at bound
      simpa [h,elapsed,phaseTicks] using bound
    have b2 : bounded (tickSecond 2 (tickSecond 1 F)) (h+1+1) := by
      rw [show h+1+1 = h+2 by omega]
      have bound := (height102 C hr base _ hy n .third).1.1
      change bounded (tickSecond 2 (tickSecond 1 F)) (elapsed n .third) at bound
      simpa [h,elapsed,phaseTicks] using bound
    have at1 := stepValues F h b0 1 _ ih
    have at2 := stepValues _ _ b1 2 _ at1
    have at3 := stepValues _ _ b2 0 _ at2
    intro p q edge
    rw [roomSucc101]
    exact at3 p q (by dsimp [h]; push_cast at edge; omega)

/-- The actual onward joint at every live witness of the named fourth-address test. -/
theorem frontierJoint (C : NNReal) (hr : Respects C) (base : Room) (m : Memory)
    (hy : flatFinish m ∈ served92 C hr base) (b : Bool) (q : V3)
    (hq : height q = elapsed (depth b .onward) .first) (p : V3)
    (live : secondOpen true ((finish b .onward (flatFinish m)).1.2 p q)) :
    (finish b .onward (flatFinish m)).1.2 p q = (⟨4,0,0,0⟩,⟨0,4,0,0⟩) := by
  let j := (finish b .onward (flatFinish m)).1.2 p q
  have field : (finish b .onward (flatFinish m)).1.2 =
      (room101 (previous102 b + 1 + 1) (flatFinish m)).1.2 := by cases b <;> rfl
  have proj := frontierProjection C hr base _ hy (previous102 b+1) p q hq
  rw [←field] at proj
  have projFront : front j = j := by
    change TwoWays.gainSecond true j = j at proj
    conv_lhs => rw [←proj]
    rw [←proj]
    simp [front,TwoWays.gainSecond,MarkWorld.partOn,MarkWorld.relay]
  have edge : height q = 3*((previous102 b + 1 + 1 : ℕ) : ℤ) := by
    cases b <;> exact hq
  have v := heightValues C hr base m hy _ p q edge
  rw [←field] at v
  change front j = _ ∨ front j = _ at v
  rw [projFront] at v
  rcases v with good|empty
  · exact good
  · change secondOpen true j at live
    rw [empty] at live
    simp [secondOpen,MarkWorld.SideOpen,zeroJ] at live

/-- The same fixed raw effect and value at every such live frontier cell on the two named trials. -/
theorem rawFrontierLevel (C : NNReal) (hr : Respects C) (base : Room) (m : Memory)
    (hy : flatFinish m ∈ served92 C hr base) (b : Bool) (q : V3)
    (hq : height q = elapsed (depth b .onward) .first) (p : V3)
    (live : secondOpen true ((finish b .onward (flatFinish m)).1.2 p q)) :
    APFSib.K2Readout.state (toCN (fieldNumber ((finish b .onward (flatFinish m)).1.2 p q)))
      addressEffect = 32 := by
  rw [frontierJoint C hr base m hy b q hq p live,scoreAsWeightForm,
    APFSib.Place.the_score_of_what_a_making_leaves]
  norm_num [TwoWays.gained,TwoWays.gainSecond,MarkWorld.partOn,TwoWays.jweight,weight]

end Seeker.Field121
