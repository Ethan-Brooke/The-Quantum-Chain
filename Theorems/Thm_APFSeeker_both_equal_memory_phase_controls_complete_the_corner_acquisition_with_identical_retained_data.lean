/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_both_equal_memory_phase_controls_complete_the_corner_acquisition_with_identical_retained_data
title: Two acquired signed values leave identical complete retained data
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Original B06 grid and retained marks, Seeker 105 and 134, Paper 24 Supplement v1.5 and Paper 1 whole-word continuation.
statement: The fixed original receiver isolates the corner and rereads both fresh records after either equal-memory cut, with preserved full task, six keys, and the complete suffix budget.
-/
import Theorems.Thm_APFSeeker_one_original_destination_reaches_a_different_signed_reading_with_the_same_book_marks_and_whole_bill
import Theorems.Thm_APFSeeker_the_two_destination_records_and_rereads_execute_on_the_original_served_history_with_six_addresses
import Theorems.Thm_APFSeeker_a_common_native_word_cannot_record_a_signed_grid_phase_from_equal_retained_data

set_option autoImplicit false
open APFPaper1.Continuation APFOne
open APFOne.OccupiedFlight (charge)
open Seeker.Dispatch (Room)
open Seeker.Destination135 (base mate baseWord mateWord launch)
open Seeker.Capture135 (first second finish middle leftBit rightBit four six)
open Seeker.Field134 (firstSite secondSite port)
open Seeker.Return (satisfies)
namespace Seeker.AcquiredPhase135

private theorem residualPort (x : Room) : port (finish x).1.2 = port x.1.2 := by
  exact (congrArg port (Capture135.isolated x)).trans (by
    simp [port,APFPaper6.TwoWaysGrid.onlyAtJ])

theorem afterControl (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    let check := Word.cons (.grid _ (.rd (0,0) true firstSite false)) (Record119.read secondSite)
    let full := (((mateWord.append first).append second).append check)
    Executes step mateWord launch mate ∧ satisfies C hr mate ∧
    (leftBit mate = false ∧ rightBit mate = false) ∧
    Executes step full launch (finish mate) ∧ Executes step check (finish mate) (finish mate) ∧
    satisfies C hr (finish mate) ∧ (leftBit (finish mate) = true ∧ rightBit (finish mate) = true) ∧
    port (finish mate).1.2 = (512,-1024) ∧
    charge full = six ∧ (∀ ε, Price086.bill86 ε full = 6*ε) ∧
    (InClass C gTwo launch ⟨gTwo,full⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo launch ⟨j,full.append u⟩ ↔
      (∃ v, Executes step u (finish mate) v) ∧ calibration gTwo (six ∪ charge u) ≤ cap C gTwo) := by
  intro check full
  obtain ⟨_,_,_,_,_,_,_,_,ran,_,task,_,val,_,_,_,_,paid,_,_,_,_,_⟩ :=
    Destination135.twoCuts C hc hr
  have nz : (port mate.1.2).1 ≠ 0 :=
    fun h => (by decide : (512 : ℤ) ≠ 0) ((congrArg Prod.fst val).symm.trans h)
  obtain ⟨one,two⟩ := Capture135.makes mate nz
  have half := (executes_append step mateWord first launch (middle mate)).2 ⟨mate,ran,one⟩
  have both := (executes_append step (mateWord.append first) second launch (finish mate)).2 ⟨_,half,two⟩
  have read := Capture135.bothRead mate
  have doneRun : Executes step full launch (finish mate) :=
    (executes_append step _ check _ _).2 ⟨_,both,read⟩
  have total : charge full = six := (Capture135.totals paid).2.2
  have size : calibration gTwo (charge full) = 6 :=
    (congrArg (calibration gTwo) total).trans Capture135.sizes.2
  refine ⟨ran,task,Capture135.freshBits false,doneRun,read,(Capture135.met C hr mate task).2,
    (Capture135.book mate).2.2,(residualPort mate).trans val,total,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge full) = _
    rw [size,mul_comm]
  · change ((∃ v, Executes step full launch v) ∧ calibration gTwo (charge full) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,doneRun⟩
  · intro j u
    exact (Close124.fitsAfter C full doneRun u).trans
      (by rw [total])

private theorem retainedScale (n : ℤ × ℤ) (x : Room) :
    ((finish x).1.1,(finish x).2) =
    ((finish (CornerScalar.state n x)).1.1,(finish (CornerScalar.state n x)).2) := rfl

theorem retained :
    ((finish base).1.1,(finish base).2) = ((finish mate).1.1,(finish mate).2) ∧
    port (finish base).1.2 ≠ port (finish mate).1.2 := by
  refine ⟨retainedScale (0,1) base,?_⟩
  intro h
  exact (by decide : ((-1024,-512) : ℤ × ℤ) ≠ (512,-1024))
    (((residualPort base).trans Destination135.values.1).symm.trans
      (h.trans ((residualPort mate).trans Destination135.values.2)))

end Seeker.AcquiredPhase135
