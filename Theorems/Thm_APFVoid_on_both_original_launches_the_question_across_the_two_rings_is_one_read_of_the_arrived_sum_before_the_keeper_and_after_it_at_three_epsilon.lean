/-
name: APFVoid_on_both_original_launches_the_question_across_the_two_rings_is_one_read_of_the_arrived_sum_before_the_keeper_and_after_it_at_three_epsilon
title: On both original launches the question across the two rings is one read of the arrived sum, before the keeper and after it, at three epsilon
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. keptTrial: after the keeper, one positive read of a cell of the sum port is that question, and a yes is three epsilon for the whole trial.
 2. original: at each of the three stops both readings are had from the two ports, and the read runs only at the third, before the keeper and after.
note: A no does not run and leaves no record. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_the_sum_and_the_difference_of_the_two_turned_arrays_arrive_together_at_two_ports_and_the_product_is_read_off_the_sum_alone
import Definitions.Def_APFVoid_TheSumAndTheDifferenceOfTheTwoTurnedArraysAndANumberReadFromThem

set_option autoImplicit false

namespace Astra.PortTrials316

open APFOne APFPaper1.Continuation LawsOfForm APFSib.TwoSums

open Seeker.Dispatch (Room)

open Seeker.Meet317 (Local port)

open Seeker.Self232 Seeker.Keep233 Seeker.Sheet222 Seeker.Knock132

open Astra.CommonRead316 Astra.DutyTrace316 Astra.DutyRooms316 Astra.SumKeeper316

open Astra.ReceivedPorts316

open Astra.JointContact316 (contact)

/-- The contact is a literal received cell. Re-executing the original
    keeper between arrival and the fixed read preserves its positive bill. -/
theorem keptTrial {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) (b : booked s) :
    let v := ((made w true).append keeper).append (Astra.RawCrossed316.query 0)
    let t := ServingMotion.finish (sumRoom true s)
    (InClass C gTwo x ⟨gTwo,v⟩ ↔ contact (CommonRead316.signs s) = true) ∧
    (contact (CommonRead316.signs s) = true →
      Seeker.Persistence307.paid C hr x v t ∧ ∀ ε, Seeker.Price086.bill86 ε v = 3*ε) := by
  have own : drawn (sumRoom true s) := by intro k; fin_cases k <;> rfl
  obtain ⟨q,_,same⟩ := preserve (make p true) own (show booked (sumRoom true s) from b)
  have read := DutyReaders316.query q (by intro k; fin_cases k <;> rfl) 0
  have iff := (same (Astra.RawCrossed316.query 0)).trans (delivered p).2.1
  refine ⟨iff,fun h => ?_⟩
  have yes := read.2 (read.1.mp (iff.mpr h))
  exact ⟨yes,yes.2.2.2.2.1⟩

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := Seeker.Source241.initial (Launch316.realInput side)
    ∃ (w : Local) (s : Room), ∀ j : Fin 3,
      let z := sumRoom true (room s j)
      let v := made (word w j) true
      Seeker.Persistence307.paid C hr x v z ∧
      (∀ alt, projection alt (port z false) (port z true) = headings (stopLabel alt j)) ∧
      (InClass C gTwo x ⟨gTwo,v.append (Astra.RawCrossed316.query 0)⟩ ↔ j=2) ∧
      (InClass C gTwo x ⟨gTwo,(v.append keeper).append (Astra.RawCrossed316.query 0)⟩ ↔ j=2) ∧
      (j=2 → Seeker.Persistence307.paid C hr x ((v.append keeper).append (Astra.RawCrossed316.query 0))
        (ServingMotion.finish z) ∧ ∀ ε,
        Seeker.Price086.bill86 ε ((v.append keeper).append (Astra.RawCrossed316.query 0)) = 3*ε) := by
  intro x
  obtain ⟨w,s,cuts⟩ := DutyRooms316.cuts C hc hr side
  refine ⟨w,s,fun j => ?_⟩
  obtain ⟨p,b,_,sig,_⟩ := cuts j
  obtain ⟨projectionEq,now,_⟩ := delivered p
  have saved := keptTrial p b
  rw [sig,JointContact316.truth.2.2,decide_eq_true_eq] at now saved
  exact ⟨make p true,fun alt => (projectionEq alt).trans (by rw [sig,labels]),now,saved⟩

end Astra.PortTrials316
