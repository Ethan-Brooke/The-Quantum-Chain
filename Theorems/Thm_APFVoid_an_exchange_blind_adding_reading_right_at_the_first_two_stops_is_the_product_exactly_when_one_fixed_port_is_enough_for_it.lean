/-
name: APFVoid_an_exchange_blind_adding_reading_right_at_the_first_two_stops_is_the_product_exactly_when_one_fixed_port_is_enough_for_it
title: An exchange-blind adding reading right at the first two stops is the product exactly when one fixed port is enough for it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. usesIff: a reading is fixed by a port on the sixteen settings exactly when it is some function of what that port shows.
 2. notDifference: the difference port alone is never enough.
 3. onePort: one of the two ports is enough exactly when the reading is the product on every array.
 4. rival: the rival needs both.
note: That one port is enough is a premise. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AReadingFixedByWhatOnePortShows
import Theorems.Thm_APFVoid_the_sum_and_the_difference_of_the_two_turned_arrays_arrive_together_at_two_ports_and_the_product_is_read_off_the_sum_alone
import Theorems.Thm_APFVoid_a_reading_that_adds_hears_only_the_sum_of_the_two_turned_arrays_exactly_when_it_has_one_shared_turn_and_two_values_then_make_it_the_product
import Definitions.Def_APFVoid_TheSumAndTheDifferenceOfTheTwoTurnedArraysAndANumberReadFromThem

set_option autoImplicit false

namespace Astra.PortSelection316

open APFSib.JointSheets APFSib.TwoSums

open Astra.CommonRead316 Astra.DutyTrace316 Astra.ReceivedPorts316

theorem usesIff (P : JointM → JointM) (R : JointM →+ GaussianInt) :
    uses P R ↔ ∃ f : JointM → GaussianInt, ∀ a : Setting, f (P (array a)) = R (array a) := by
  constructor
  · intro h
    classical
    let f (M : JointM) : GaussianInt :=
      if e : ∃ a : Setting, P (array a) = M then R (array e.choose) else 0
    refine ⟨f,fun a => ?_⟩
    have ex : ∃ b : Setting, P (array b) = P (array a) := ⟨a,rfl⟩
    simp only [f,dif_pos ex]
    exact h _ _ ex.choose_spec
  · rintro ⟨f,h⟩ a b eq
    exact (h a).symm.trans ((congrArg f eq).trans (h b))

/-- The calibrated value after A precludes reading the difference alone
    if the reading is invariant under exchanging the rings. -/
theorem notDifference (R : JointM →+ GaussianInt) (swap : ∀ A, R A.transpose = R A)
    (mid : R (array (cut 1)) = headings 1) : ¬ uses minus R := by
  let a := cut 1
  let b : Setting := (a.2,a.1)
  let c := move false (move false a)
  have data : minus (array b) = minus (array c) ∧ array b = (array a).transpose ∧
      array c = -(array a) := by decide
  intro only
  have eq := only b c data.1
  rw [data.2.1,data.2.2,swap,map_neg] at eq
  change R (array (cut 1)) = -R (array (cut 1)) at eq
  rw [mid] at eq
  exact (show headings 1 ≠ -headings 1 from by decide) eq

theorem onePort (R : JointM →+ GaussianInt) (swap : ∀ A, R A.transpose = R A)
    (start : R (array (cut 0)) = headings 0) (mid : R (array (cut 1)) = headings 1) :
    (uses plus R ∨ uses minus R) ↔ ∀ A, R A = productReading A := by
  constructor
  · intro h
    exact SumOnly316.calibrated R (h.resolve_right (notDifference R swap mid)) start mid
  · intro all
    left
    intro a b eq
    rw [all,all]
    exact (SumCommon316.mixedIff _ _).mp eq

/-- The actual two-coordinate rival uses both ports essentially, even if
    the decoder may be arbitrary on each port. -/
theorem rival : ¬ uses plus (reader true) ∧ ¬ uses minus (reader true) := by
  constructor
  · intro only
    let aa := move false (move false (cut 0))
    have eq : plus (array aa) = plus (array (cut 2)) := by decide
    exact (show reader true (array aa) ≠ reader true (array (cut 2)) from by decide) (only _ _ eq)
  · exact notDifference _ (symmetric _) (threeValues _).2.1

end Astra.PortSelection316
