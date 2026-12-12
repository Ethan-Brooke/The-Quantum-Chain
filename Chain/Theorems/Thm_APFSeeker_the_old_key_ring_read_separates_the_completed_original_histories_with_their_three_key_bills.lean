/-
APF Foundation Ledger — research candidate, 2026-12-10.
name: APFSeeker_the_old_key_ring_read_separates_the_completed_original_histories_with_their_three_key_bills
title: The original cell test separates the two completed serving histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original Operational106, Double106 and record 161 scope four. Builder 611, Seeker 109 and the unmodified serving process.
status: The original two histories, with the supplied initial memory and all original accounting.
statement: On the named example and on the specified settled sector the completed old-key read separates the control and knocked trials.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_knock_trial_has_an_exact_profile_test_and_serves_with_its_original_bill
import Definitions.Def_APFSeeker_TheTwoHistoricalChoicesAndTheirCellTest
import Theorems.Thm_APFSeeker_two_knocks_leave_both_feedback_forms_crossed_twice_and_reverse_a_settled_ring_read
set_option autoImplicit false
open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6
open APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)
open Seeker.Lineage091 (atSix91 nextSix91)
open Seeker.Lineage092 (filterInput92)
open Seeker.Families090 (cellTest90)
open Seeker.Double106 (afterTwo twice ringExample)
open Seeker.Lineage091 (sixRuns91 homeFilter91 wholeHome91)
open Seeker.Families090 (cellTestRuns90 cellTestKeys90)
namespace Seeker.Operational106
theorem checkedAt (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side hit : Bool) (m : Memory) (j : Fin 18) :
    (InClass C gTwo (start site side m) ⟨gTwo,testedAt hit j⟩ ↔ value ((finish m hit).2.2 j) = true) ∧
    charge (testedAt hit j) = keys ∧ ∀ ε, bill86 ε (testedAt hit j) = 3*ε := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,price,_⟩ := namedService C hc hr side hit m
  have cert := cellTestKeys90 j
  have cap := (ServingMotion.admitted_from_start C hc site Finset.univ).2
  have combined := Finset.union_eq_left.mpr cert
  have total : charge (testedAt hit j) = keys := by rw [testedAt,charge_append,price,combined]
  refine ⟨?_,total,Seeker.Service097.priced97 _ total⟩
  have room := cellTestRuns90 C (finish m hit) j
  have small : calibration gTwo (charge (cellTest90 j)) ≤ APFOne.cap C gTwo :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card cert)) cap
  have enough : calibration gTwo (keys ∪ charge (cellTest90 j)) ≤ APFOne.cap C gTwo :=
    combined.symm ▸ cap
  have tail := future C hc hr side hit m (cellTest90 j)
  exact tail.trans ((and_congr_right (fun _ => iff_of_true enough small)).trans room)

theorem offAtFinish (m : Memory) (hit : Bool) (j : Fin 18) :
    (finish m hit).2.2 j = (inlet m hit).2.2 j :=
  a_cell_off_the_list_drawn_is_that_cell twoModulators.dims (written m hit).2 j

theorem originalExample :
    value ((finish ringExample false).2.2 2) = true ∧
    value ((finish ringExample true).2.2 2) = false := by
  have control : value ((inlet ringExample false).2.2 2) = true := by decide +kernel
  have knocked : value ((inlet ringExample true).2.2 2) = false := by decide +kernel
  exact ⟨(congrArg value (offAtFinish ringExample false 2)).trans control,
    (congrArg value (offAtFinish ringExample true 2)).trans knocked⟩

/-- The witness distinguishing the completed double-knock history from its
unmodified control is an original positive read in the three spent keys. -/
theorem wholeSeparation (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    InClass C gTwo (start site side ringExample) ⟨gTwo,tested false⟩ ∧
      ¬InClass C gTwo (start site side ringExample) ⟨gTwo,tested true⟩ := by
  exact ⟨(checkedAt C hc hr side false ringExample 2).1.mpr originalExample.1,
    fun h => Bool.noConfusion (originalExample.2.symm.trans ((checkedAt C hc hr side true ringExample 2).1.mp h))⟩

/-- Whichever full diagnostic history is admitted still meets the carried
task after the read, an actual marks wire followed by a positive guard. -/
theorem testedTask (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side hit : Bool) (m : Memory) (j : Fin 18)
    (ad : InClass C gTwo (start site side m) ⟨gTwo,testedAt hit j⟩) :
    ∃ z, Executes step (testedAt hit j) (start site side m) z ∧ satisfies C hr z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,met,pre,_,_,_⟩ := namedService C hc hr side hit m
  obtain ⟨⟨z,whole⟩,_⟩ := ad
  obtain ⟨u,first,last⟩ := (executes_append step _ _ _ _).mp whole
  have eq := (Seeker.Pair083.reached83 _ first).symm.trans (Seeker.Pair083.reached83 _ pre)
  subst u
  have agree : ReturnTest.agrees z (finish m hit) := by
    obtain ⟨u,⟨_,hu⟩,v,⟨allowed,hv⟩,last⟩ := last
    change v = z at last
    subst z; subst v; subst u
    refine ⟨rfl,?_,?_⟩
    · intro i
      have own : value ((finish m hit).2.1 i) = true := by
        change value (drawCell twoModulators.dims (written m hit).2
          (.beside (embed (marksAt twoModulators Finset.univ i)) (.var i.val))) = true
        rw [show marksAt twoModulators Finset.univ i = marked by simp [marksAt,APFMark.Listed.marksAt]]
        rfl
      exact allowed.trans own.symm
    · intro j
      exact congrArg value (a_cell_off_the_list_drawn_is_that_cell twoModulators.dims (finish m hit).2 j)
  have h : Seeker.Return.cls C z = Seeker.Return.cls C (finish m hit) :=
    Quot.sound (ReturnTest.agree_gives_same_profile C _ _ agree)
  refine ⟨_,whole,?_⟩
  intro q hq
  rw [h]
  exact met q hq
theorem heldSeparation (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) (m : Memory)
    (held : Seeker.Joint082.settled82 (cut m).2) :
    InClass C gTwo (start site side m) ⟨gTwo,testedAt false 4⟩ ↔
      ¬InClass C gTwo (start site side m) ⟨gTwo,testedAt true 4⟩ := by
  have bit := Seeker.Double106.heldBit (cut m) held
  change value ((inlet m true).2.2 4) = !(value ((inlet m false).2.2 4)) at bit
  have e := (congrArg value (offAtFinish m true 4)).trans
     (bit.trans (congrArg (fun x => !(value x)) (offAtFinish m false 4).symm))
  rw [(checkedAt C hc hr side false m 4).1,(checkedAt C hc hr side true m 4).1]
  exact ((by decide : ∀ b : Bool, b = true ↔ ¬(!b) = true) _).trans
    (not_congr (congrArg (fun b => b = true) e).to_iff.symm)
end Seeker.Operational106
