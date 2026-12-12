/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_incoming_field_selects_the_fourth_address_record_on_the_original_served_trial
title: The incoming field gives the fourth-address effect its distinguishing value on the original trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 37 Supplement v0.17, original grid make and read, and the place effect.
status: Either named original preparation and either prescribed outward depth.
statement: On the same original launch the forward frontier contains a joint of effect value one. The recovery field vanishes there. The native make applies this projector to the field and leaves a positive record for the matching read. The whole task and complete resource union are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_fourth_address_effect_reads_the_native_four_corner_field_in_the_chain_score
import Theorems.Thm_APFSeeker_the_incoming_frontier_level_of_the_native_fourth_address_effect_is_one
import Theorems.Thm_APFSeeker_the_raw_frontier_level_is_thirty_two_on_the_named_live_fourth_address
import Theorems.Thm_APFSeeker_the_held_ring_scores_agree_where_the_original_fourth_address_separates
import Theorems.Thm_APFSeeker_neither_side_can_be_written_at_the_fourth_probe_site_after_the_local_return

set_option autoImplicit false
open Matrix
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOne.TicksBeforePair (site)
open APFOccupant.RingWords (toCN)
open APFSib.Place (toC makingM stateAt)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (flatFinish sameWord)
open Seeker.Reuse116 (prefixWord depth finish)
open Seeker.Record119 (bit read)
open Seeker.Radius102 (test probeKey elapsed)
open Seeker.Coupling (height)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)

namespace Seeker.Field121

/-- The original make is enabled at q when a local joint in its incoming slice gives a positive
four-coordinate effect score. Its reread is at the same paid address. -/
theorem acquiredIff (q : V3) (y : Room) :
    (∃ z, Executes step ((test .first q).append (read q)) y z ∧ bit q z = true) ↔
      ∃ p : V3, 0 < APFSib.K2Readout.state (toCN (fieldNumber (y.1.2 p q))) addressEffect := by
  rw [Seeker.Held120.recordedIff]
  exact exists_congr fun _ => (rawPositive _).symm

/-- The actual make applies the same matrix on the entire slice and clears the other slices. -/
theorem executedProjection (q : V3) {y z : Room} (go : Executes step (test .first q) y z) :
    (∀ p : V3, toC (z.1.2 p q) = makingM false true *ᵥ toC (y.1.2 p q)) ∧
    (∀ p v : V3, v ≠ q → z.1.2 p v = TwoWaysGrid.zeroJ) := by
  obtain ⟨_,rfl⟩ := (Seeker.Record119.writeIff q y z).mp go
  constructor
  · intro p
    change toC (TwoWaysGrid.madeSecondF q true y.1.2 p q) = _
    simp [TwoWaysGrid.madeSecondF,APFSib.Place.toC_gainSecond]
  · intro p v off
    change TwoWaysGrid.madeSecondF q true y.1.2 p v = _
    simp only [TwoWaysGrid.madeSecondF,if_neg off]

/-- On these two named routes the same incoming effect and fixed level select exactly
the physical make and reread, before the outcome or resulting field is known. -/
theorem recordsLevel (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (base : Room) (m : Seeker.Contact.Memory)
    (run : Executes step sameWord.val.2 base (flatFinish m)) (ad : InClass C gTwo base sameWord.val)
    (task : satisfies C hr (flatFinish m)) (b : Bool) (q : V3)
    (high : height q = elapsed (depth b .onward) .first) (r : Seeker.Reuse116.Route)
    (choice : r = .onward ∨ r = .recover) :
    let y := finish b r (flatFinish m)
    (∃ z, Executes step ((test .first q).append (read q)) y z ∧ bit q z = true) ↔
      ∃ p : V3, APFSib.K2Readout.state (toCN (fieldNumber (y.1.2 p q))) addressEffect = 32 := by
  dsimp only
  rw [acquiredIff]
  constructor
  · rintro ⟨p,pos⟩
    rcases choice with rfl | rfl
    · have hy : flatFinish m ∈ Seeker.Lineage092.served92 C hr base := ⟨base,rfl,ad,run,task⟩
      exact ⟨p,rawFrontierLevel C hr base m hy b q high p ((rawPositive _).mp pos)⟩
    · have dark := Seeker.Probe119.recoveredFieldZero C hc hr run ad task b q high p
      have live := (rawPositive _).mp pos
      rw [dark] at live
      simp [TwoWays.secondOpen,MarkWorld.SideOpen,TwoWaysGrid.zeroJ] at live
  · rintro ⟨p,val⟩
    exact ⟨p,by rw [val]; norm_num⟩

/-- One original trial with both route prefixes, the field comparison, the executed positive
make and read, and admission against the union with the entire spent prefix. -/
theorem named121 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    (∀ r, Executes step (prefixWord b r) x (finish b r y) ∧
      InClass C gTwo x ⟨gTwo,prefixWord b r⟩ ∧ satisfies C hr (finish b r y) ∧
      charge (prefixWord b r) = keys ∧ ∀ ε, bill86 ε (prefixWord b r) = 3*ε) ∧
    ∃ q : V3, height q = elapsed (depth b .onward) .first ∧
      let k := probeKey .first q
      let hist := ((prefixWord b .onward).append (test .first q)).append (read q)
      let out := finish b .onward y
      let back := finish b .recover y
      k ∉ keys ∧ bit q out = false ∧ bit q back = false ∧
      (∃ p : V3, stateAt (toC (out.1.2 p q)) (makingM false true) = 1 ∧
        APFSib.K2Readout.state (toCN (fieldNumber (out.1.2 p q))) addressEffect = 32) ∧
      (∀ p : V3, back.1.2 p q = TwoWaysGrid.zeroJ ∧
        stateAt (toC (back.1.2 p q)) (makingM false true) = 0 ∧
        APFSib.K2Readout.state (toCN (fieldNumber (back.1.2 p q))) addressEffect = 0) ∧
      (¬ ∃ z, Executes step (test .first q) back z) ∧
      charge hist = insert k keys ∧ (∀ ε, bill86 ε hist = 4*ε) ∧
      (InClass C gTwo x ⟨gTwo,hist⟩ ↔ 4 ≤ cap C gTwo) ∧
      ∃ z, Executes step (test .first q) out z ∧
        (∀ p : V3, toC (z.1.2 p q) = makingM false true *ᵥ toC (out.1.2 p q)) ∧
        Executes step hist x z ∧ bit q z = true ∧ Executes step (read q) z z ∧ satisfies C hr z ∧
        ∀ {u : Ctx} (w : Word Fr gTwo u), InClass C gTwo x ⟨u,hist.append w⟩ ↔
          (∃ v, Executes step w z v) ∧ calibration gTwo (insert k keys ∪ charge w) ≤ cap C gTwo := by
  intro x y
  obtain ⟨present,member,ad,run,task,routes,q,high,fresh,blank,shut,_,paid,price,allowed,z,
      made,lit,reread,_,whole,served,_,tails⟩ := Seeker.Whole119.named119 C hc hr side b m
  obtain ⟨p,live⟩ := ((Seeker.Record119.writeIff q _ z).mp made).1
  have hy : y ∈ Seeker.Lineage092.served92 C hr x := ⟨x,rfl,ad,run,task⟩
  refine ⟨present,member,ad,run,task,routes,q,high,fresh,(blank .onward).1,(blank .recover).1,
    ⟨p,frontierLevel C hr x y hy b q high p live,rawFrontierLevel C hr x m hy b q high p live⟩,?_,shut,paid,
    price,allowed,z,made,(executedProjection q made).1,whole,lit,reread,served,@tails⟩
  intro v
  have zero := Seeker.Probe119.recoveredFieldZero C hc hr run ad task b q high v
  have dark : ¬ TwoWays.secondOpen true ((finish b .recover y).1.2 v q) := by
    rw [zero]
    simp [TwoWays.secondOpen,MarkWorld.SideOpen,TwoWaysGrid.zeroJ]
  exact ⟨zero,(localZero _).mpr dark,(rawZero _).mpr dark⟩

end Seeker.Field121
