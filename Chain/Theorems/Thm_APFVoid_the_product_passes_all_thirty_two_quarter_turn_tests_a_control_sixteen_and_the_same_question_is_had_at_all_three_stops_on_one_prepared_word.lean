/-
name: APFVoid_the_product_passes_all_thirty_two_quarter_turn_tests_a_control_sixteen_and_the_same_question_is_had_at_all_three_stops_on_one_prepared_word
title: The product passes all thirty-two quarter-turn tests, a control sixteen, and the same question is had at all three stops on one prepared word
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. measured: the product passes 32, the control 16, the exchange-blind reading none.
 2. originalValues, switchedPaid: any reading that exchange leaves alone can be asked for a value on both original launches, at once, after a knock of the first, and after a knock of both. A yes is three epsilon.
note: Each stop is a fresh trial. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheQuarterTurnOfAGaussianWholeNumberTheControlAndTheThreeStops
import Theorems.Thm_APFVoid_for_a_reading_that_adds_and_exchange_leaves_alone_the_thirty_two_quarter_turn_tests_are_two_equalities_so_more_than_sixteen_give_all
import Theorems.Thm_APFVoid_any_yes_or_no_of_the_six_exchange_blind_readings_is_one_wire_and_one_question_at_three_epsilon_at_either_delivery_time_on_both_launches
import Definitions.Def_APFVoid_TheSixDeliveredValuesFromThreeAndHowManyQuarterTurnTestsPass
import Definitions.Def_APFVoid_TheWireThatReadsAnyTableOfTheSixExchangeBlindReadings

set_option autoImplicit false

namespace Astra.NumericalInteractions316

open APFSib.JointSheets Astra.CommonRead316 Astra.Interactions316 Astra.HeldCross316

open Astra.ExchangeMates316 (oneNumber leftSign rightSign)

open Astra.ExchangeMates316.Families (product)

theorem quarterTurn (z : GaussianInt) : turn (turn z) = -z := by apply Zsqrtd.ext <;> rfl

theorem controlSwap (A : JointM) : control A.transpose = control A := by
  apply Zsqrtd.ext <;> simp [control,productReading,Matrix.transpose_apply] <;> ring

theorem measured : score product turn = 32 ∧ score control turn = 16 ∧ score oneNumber turn = 0 ∧
    control (array east) ≠ control (array west) := by decide

open APFOne LawsOfForm APFPaper1.Continuation Seeker.Self232 Seeker.Meet317

open Seeker.Dispatch (Room)

open Astra.SumKeeper316

private theorem codeValue {Y : Type*} (R : JointM → Y) (swap : ∀ A, R A.transpose = R A)
    (t : Setting) : R (array (representatives (vertex t))) = R (array t) := by
  have same : ∀ u : Setting, array (representatives (vertex u)) = array u ∨
      array (representatives (vertex u)) = (array u).transpose := by decide
  rcases same t with e|e
  · exact congrArg R e
  · exact (congrArg R e).trans (swap _)

/-- The same numerical query is available at either cut on either original launch. -/
theorem originalValues {Y : Type*} [DecidableEq Y] (R : JointM → Y)
    (swap : ∀ A, R A.transpose = R A) (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side : Bool) (a : Setting) (value : Y) :
    let x := Seeker.Source241.initial (Astra.Launch316.realInput side)
    let test := inspect (fun j => decide (R (array (representatives j)) = value))
    ∃ (w : Local) (s : Room), paid C hr x w s ∧ booked s ∧ CommonRead316.signs s = a ∧
      ∀ d : Option Bool, let u := (deliver w d).append test
        (InClass C gTwo x ⟨gTwo,u⟩ ↔ R (array (advance d a)) = value) ∧
        (R (array (advance d a)) = value → ∀ ε, Seeker.Price086.bill86 ε u = 3*ε) := by
  obtain ⟨w,s,p,b,sa,answers⟩ := launched C hc hr side a
    (fun j => decide (R (array (representatives j)) = value))
  refine ⟨w,s,p,b,sa,fun d => ?_⟩
  simpa only [codeValue R swap,decide_eq_true_eq] using answers d

/-- All three stopping times share one prepared word. On fresh executions
    the same numerical query is available immediately, after A, and after AB. -/
theorem switchedPaid {Y : Type*} [DecidableEq Y] (R : JointM → Y)
    (swap : ∀ A, R A.transpose = R A) (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := Seeker.Source241.initial (Astra.Launch316.realInput side)
    ∃ (w : Local) (s : Room), paid C hr x w s ∧ booked s ∧ CommonRead316.signs s = west ∧
      ∀ (j : Fin 3) (val : Y),
        let v := stops (fun i u => delay u (some i)) w j
        let u := (ExchangeMates316.watched true v).append (inspect (fun k => decide (R (array (representatives k)) = val)))
        let yes := R (array (stops move west j)) = val
        (InClass C gTwo x ⟨gTwo,u⟩ ↔ yes) ∧ (yes → ∀ ε, Seeker.Price086.bill86 ε u = 3*ε) := by
  intro x
  obtain ⟨w,s,p,b,l,r,_⟩ := Astra.ExchangeMates316.original C hc hr side west.1 west.2
  have sa : CommonRead316.signs s = west := Prod.ext l r
  obtain ⟨q,g,a⟩ := atCut p (some false)
  obtain ⟨rr,h,c⟩ := atCut q (some true)
  have bb : booked (place s (some false)) := by unfold booked; rw [g]; exact b
  have cc : booked (place (place s (some false)) (some true)) := by unfold booked; rw [h]; exact bb
  refine ⟨w,s,p,b,sa,?_⟩
  intro j val
  let f (k : Fin 6) := decide (R (array (representatives k)) = val)
  have e₀ := paidTable p b f
  have e₁ := paidTable q bb f
  have e₂ := paidTable rr cc f
  simp only [f,codeValue R swap,decide_eq_true_eq,a,c,sa] at e₀ e₁ e₂
  fin_cases j
  · exact e₀
  · exact e₁
  · exact e₂

end Astra.NumericalInteractions316
