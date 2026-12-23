/-
name: APFVoid_the_sum_and_the_difference_of_the_two_turned_arrays_arrive_together_at_two_ports_and_the_product_is_read_off_the_sum_alone
title: The sum and the difference of the two turned arrays arrive together at two ports, and the product is read off the sum alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. coordinates, intact: the sum port holds the product and nothing else; the two ports together hold the array.
 2. ports: on any paid preparation both arrive at once at the original two ports.
 3. projections: the product reads the sum port alone, and the rival reads one part from each.
 4. delivered: a positive question of one cell of the sum port is the question across the two rings.
note: Both ports arrive at one price, so the price does not choose the sum. One proof line is regrouped, so that the log is empty. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheSumAndTheDifferenceOfTheTwoTurnedArraysAndANumberReadFromThem
import Theorems.Thm_APFVoid_one_fixed_question_across_the_two_rings_runs_only_at_the_third_stop_and_a_four_heading_reading_keeps_its_answer_exactly_with_the_shared_turn
import Definitions.Def_APFVoid_AQuestionAcrossTheTwoRingsAndTheWireThatAsksIt

set_option autoImplicit false

namespace Astra.ReceivedPorts316

open LawsOfForm APFOne APFPaper1.Continuation APFSib.JointSheets APFSib.TwoSums

open Seeker.Dispatch (Room)

open Seeker.Meet317 (Local port runAt see tap takeSlot addSub limbs)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Astra.DutyTrace316 Astra.CommonRead316 Astra.SumKeeper316

open Astra.DutyReaders316 (answers)

open Astra.JointContact316 (contact)

theorem projections : ∀ (a : Setting) (alt : Bool),
    projection alt (plus (array a)) (minus (array a)) = reader alt (array a) := by decide

theorem coordinates (A : JointM) :
    (⟨plus A 0 1,plus A 1 1⟩ : GaussianInt) = productReading A ∧
    plus A 0 0 = -(productReading A).im := by
  constructor
  · apply Zsqrtd.ext <;> (simp [plus,knockFirst,knockSecond,productReading]; try ring)
  · simp [plus,knockFirst,knockSecond,productReading]

theorem intact (A B : JointM) :
    plus A = plus B ∧ minus A = minus B ↔ A=B := by
  constructor
  · rintro ⟨h,k⟩
    have first (i j : Fin 2) : knockFirst A i j = knockFirst B i j := by
      have e := congrFun (congrFun h i) j
      have f := congrFun (congrFun k i) j
      change knockFirst A i j + knockSecond A i j = knockFirst B i j + knockSecond B i j at e
      change knockFirst A i j - knockSecond A i j = knockFirst B i j - knockSecond B i j at f
      omega
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | exact first 1 0 | exact first 1 1 | exact neg_inj.mp (first 0 0) | exact neg_inj.mp (first 0 1)
  · rintro rfl; exact ⟨rfl,rfl⟩

theorem ports {C : NNReal} {hr : Respects C} {x s : Room} {w : Local} (p : paid C hr x w s) :
    let r := sumRoom true s
    port r false = plus (array (CommonRead316.signs s)) ∧
    port r true = minus (array (CommonRead316.signs s)) := by
  obtain ⟨l,r⟩ := the_two_terms true s p.2.2.1.2.2
  have a := addSub (runAt (forkTwo true) s)
  rw [l,r,Seeker.Meet317.raw] at a
  exact a

/-- At the mixed port's first physical cell, a positive read itself tests the
    original joint contact. No display wire or branch-dependent decoder. -/
private theorem firstCell (z : Room) :
    answers (runAt Seeker.Meet317.meet z) 0 = true ↔
    port (runAt Seeker.Meet317.meet z) false 0 0 = 2 := by
  change see (runAt (Seeker.Meet317.layout Seeker.Meet317.combine) z) (tap 0 0 0) = true ↔
    Seeker.Meet317.asInt (see (runAt (Seeker.Meet317.layout Seeker.Meet317.combine) z) (tap 0 0 0))
      (see (runAt (Seeker.Meet317.layout Seeker.Meet317.combine) z) (tap 1 0 0)) = 2
  rw [takeSlot _ _ 0 (by decide),takeSlot _ _ 1 (by decide)]
  simp only [Seeker.Meet317.combine,Seeker.Meet317.both,Seeker.Meet317.invert]
  cases see z (tap 0 0 0) <;> cases see z (tap 1 0 0) <;> decide

theorem delivered {C : NNReal} {hr : Respects C} {x s : Room} {w : Local} (p : paid C hr x w s) :
    let r := sumRoom true s
    let v := (made w true).append (Astra.RawCrossed316.query 0)
    (∀ alt, projection alt (port r false) (port r true) = reader alt (array (CommonRead316.signs s))) ∧
    (InClass C gTwo x ⟨gTwo,v⟩ ↔ contact (CommonRead316.signs s) = true) ∧
    (contact (CommonRead316.signs s) = true → Seeker.Persistence307.paid C hr x v r) := by
  intro r v
  obtain ⟨pos,neg⟩ := ports p
  have own : drawn r := by intro k; fin_cases k <;> rfl
  have read := DutyReaders316.query (make p true) own 0
  have mark := firstCell (runAt (forkTwo true) s)
  change answers r 0 = true ↔ port r false 0 0 = 2 at mark
  have eq : ∀ a : Setting, plus (array a) 0 0 = 2 ↔ contact a = true := by decide
  rw [pos,eq] at mark
  exact ⟨fun alt => by rw [pos,neg]; exact projections _ _, read.1.trans mark,fun h => read.2 (mark.mpr h)⟩

end Astra.ReceivedPorts316
