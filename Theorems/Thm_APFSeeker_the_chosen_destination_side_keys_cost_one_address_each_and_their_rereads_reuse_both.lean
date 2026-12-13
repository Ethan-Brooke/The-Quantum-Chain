/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_the_chosen_destination_side_keys_cost_one_address_each_and_their_rereads_reuse_both
title: Each output side uses one fresh address and rereading reuses both
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 24 Supplement v1.5, the original two-way grid, B06 service, and the reached field of flight 134.
statement: The complete selected histories cost four, five and six epsilon. Rereading both leaves the six-address union unchanged.
-/
import Definitions.Def_APFSeeker_TheTwoDestinationSideRecordsAtTheReachedSignedCorner
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Dispatch (keys)
open Seeker.Field134 (firstSite secondSite)
namespace Seeker.Capture135

theorem freshKeys : leftKey ∉ four ∧ rightKey ∉ five := by
  unfold five four
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  simp [leftKey,rightKey,Match128.key,Close124.key,Close124.entry,
    Radius102.probeKey,TickOrbit101.phase,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec,TwoWaysGrid.recAt,
    TwoWays.axisOf]

theorem readCosts : charge first = {leftKey} ∧ charge second = {rightKey} ∧
    charge (.cons (.grid _ (.rd (0,0) true firstSite false)) (Record119.read secondSite)) =
      {leftKey,rightKey} := by
  refine ⟨Close124.price _ _,?_,?_⟩
  · simp [Record119.read,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,rightKey,
      Radius102.probeKey,inlE,TickOrbit101.phase]
  · simp [charge,Record119.read,Word.single,keptByFragments,keptFrag,TiedGrid.kf,leftKey,rightKey,
      Close124.key,Close124.entry,Radius102.probeKey,inlE,TickOrbit101.phase]

theorem totals {w : Word Fr gTwo gTwo} (hw : charge w = four) :
    charge (w.append first) = five ∧ charge ((w.append first).append second) = six ∧
    charge (((w.append first).append second).append
      (.cons (.grid _ (.rd (0,0) true firstSite false)) (Record119.read secondSite))) = six := by
  obtain ⟨one,two,both⟩ := readCosts
  have a : charge (w.append first) = five := by
    rw [charge_append,hw,one,Finset.union_singleton]
  have b : charge ((w.append first).append second) = six := by
    rw [charge_append,a,two,Finset.union_singleton]
  refine ⟨a,b,?_⟩
  rw [charge_append,b,both]
  apply Finset.union_eq_left.mpr
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl | h
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · obtain rfl := Finset.mem_singleton.mp h
    exact Finset.mem_insert_self _ _

theorem sizes : calibration gTwo five = 5 ∧ calibration gTwo six = 6 := by
  have old := Run128.sizeAll
  rw [Run128.chargeAll] at old
  change (four.card : NNReal) = 4 at old
  have fiveSize : (five.card : NNReal) = 5 := by
    change ((insert leftKey four).card : NNReal) = 5
    rw [Finset.card_insert_of_notMem freshKeys.1,Nat.cast_add,old]
    norm_num
  refine ⟨fiveSize,?_⟩
  change ((insert rightKey five).card : NNReal) = 6
  rw [Finset.card_insert_of_notMem freshKeys.2,Nat.cast_add,fiveSize]
  norm_num

end Seeker.Capture135
