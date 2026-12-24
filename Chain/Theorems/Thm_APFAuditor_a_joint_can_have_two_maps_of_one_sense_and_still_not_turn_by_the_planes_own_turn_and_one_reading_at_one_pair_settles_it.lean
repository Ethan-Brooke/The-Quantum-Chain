/-
name: APFAuditor_a_joint_can_have_two_maps_of_one_sense_and_still_not_turn_by_the_planes_own_turn_and_one_reading_at_one_pair_settles_it
title: A joint can have two maps of one sense and still not turn by the plane's own turn, and one reading at one pair settles it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 243, 21 December 2026, Closet auditor/243, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. A field name is written as on the tree. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. shear: both maps have the positive sense, and neither is the plane's turn or its reverse.
 2. forward_test: with the two turns the same, both are the plane's turn exactly when one pair reads so.
 3. commuting_positive: a quarter map of positive sense that commutes with the plane's own knock is the plane's turn.
note: So "the same way round as each other" and "forward" are two things. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AJointWithBothMapsOfPositiveSenseThatIsAShearOfThePlanesTurn
import Theorems.Thm_APFAuditor_a_turn_acts_on_such_a_reading_by_a_fixed_map_exactly_when_equal_readings_stay_equal_and_each_of_the_conditions_is_needed
import Definitions.Def_APFAuditor_ThreeReadingsOfOneRawBlockThatEachFailOneCondition

set_option autoImplicit false

namespace Auditor.Joint243

open Builder.Orient572 Sib.Orient641

theorem shear : 0 < positive.T.c ∧ 0 < positive.V.c ∧
    positive.F e0 = (1,0) ∧ positive.F e1 = (1,1) ∧
    positive.T ≠ turnLin ∧ positive.T ≠ turnLin.neg := by
  refine ⟨by decide,by decide,?_,?_,?_,?_⟩
  · simp [positive,e0]
  · simp [positive,e1]
  · intro h
    have e := congrArg Lin.a h
    norm_num [positive, turnLin] at e
  · intro h
    have e := congrArg Lin.a h
    norm_num [positive, turnLin, Lin.neg] at e

/-- Given the relative law, checking one calibrated response is exact.
    This asks for the actual turn in the given chart, not merely its sign. -/
theorem forward_test (F : Raw →+ Plane) (h : Shared F) :
    (∀ x, F (knock1 x) = turn (F x) ∧ F (knock2 x) = turn (F x)) ↔
    F e1 = turn (F e0) := by
  refine ⟨fun a => ?_, fun e x => ?_⟩
  · have k : knock2 e0 = e1 := by simp [e0,e1,knock2]
    rw [← k]
    exact (a e0).2
  have form (r : Raw) : F r = (prodR r).1 • F e0 + (prodR r).2 • turn (F e0) := by
    rw [rep F h r,lift_eq,map_add,map_zsmul,map_zsmul,e]
  suffices t : F (knock2 x) = turn (F x) from ⟨(h x).trans t,t⟩
  rw [form (knock2 x),form x,(prodR_knocks x).2]
  ext <;> simp [turn]
  ring

/-- If an independent binding supplies commutation with the plane's own knock,
    and the first turn has positive sense, it must be the plane's turn. -/
theorem commuting_positive (T : Lin) (ht : T.IsQuarter) (p : 0 < T.c)
    (hc : ∀ v, T.app (turn v) = turn (T.app v)) : T = turnLin := by
  have j : turnLin.IsQuarter := by
    rintro ⟨a,b⟩
    simp [turnLin]
  have c : ∀ v, turnLin.app (T.app v) = T.app (turnLin.app v) := by
    intro v
    rw [turnLin_app,turnLin_app, hc]
  rcases equal_or_opposite turnLin T j ht c with e|e
  · exact e
  · rw [e] at p
    norm_num [Lin.neg,turnLin] at p

end Auditor.Joint243
