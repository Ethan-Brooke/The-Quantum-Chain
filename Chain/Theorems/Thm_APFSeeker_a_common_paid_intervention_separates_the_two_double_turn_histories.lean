/-
APF Foundation Ledger — private research, Seeker 294
name: APFSeeker_a_common_paid_intervention_separates_the_two_double_turn_histories
title: A common paid intervention separates the two double turn histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, 293 and master c9a3405e.
statement: A common paid intervention separates the two double turn histories. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_double_turns_leave_opposite_original_answers_and_equal_joint_readings
import Theorems.Thm_APFSeeker_one_heading_must_hold_at_comparison_cuts_only_for_the_fixed_question_assignment
import Theorems.Thm_APFSeeker_allowing_the_same_reference_sequence_separates_all_sixteen_held_pairs

set_option autoImplicit false

namespace Seeker.Track294

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292
open APFPaper6.TurnRule3 (V3)
open Seeker.Home293 (fits)
open APFTwoG.TwoWays (jquarter)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

/-- A common three-block intervention exposes the pre-existing first-ring sign.
    No prior sign is supplied to either word. -/
theorem revisit (h : served C hr b w s a) :
    let v := Home293.again w 3
    let t := Home293.reached s 3
    served C hr b v t (a.1,3) ∧
    (ready C b (checked v true) ↔ allowed C b w) ∧
    (ready C b (checked v false) ↔ ¬allowed C b w) ∧
    ∀ z, ready C b (checked v z) →
      served C hr b (checked v z) (finish t) (a.1,3) ∧
      Withdraw191.joined C hr b v (checked v z) t (finish t) := by
  have d := (Home293.fromAny h 0).1
  have e := (singlePositive d).trans ((aligned _ d).2.1.trans (fixedRead h).1.symm)
  exact ⟨d,e,(markTestsMatrix d).2.trans (not_congr e),
    fun z r => (probe d z).2 ((probe d z).1.mp r)⟩

theorem revealAfterTwo (h : served C hr b w s a) (p q : V3) :
    let v := twiceWord w true
    let u := twiceWord w false
    let l := Home293.again v 3
    let r := Home293.again u 3
    APFSib.Predictor.SameFuture shift view (afterTwo a true) (afterTwo a false) ∧
    ¬ APFSib.Predictor.SameFuture extend view (afterTwo a true) (afterTwo a false) ∧
    (ready C b (checked l true) ↔ ready C b (checked r false)) ∧
    (ready C b (checked l true) ↔ ¬ready C b (checked r true)) ∧
    matrixOf (asOne (Home293.reached (twiceRoom s true) 3)) ≠
      matrixOf (asOne (Home293.reached (twiceRoom s false) 3)) := by
  obtain ⟨x,y,_,_,_,f,g⟩ := double h p q
  obtain ⟨u,l,_,_⟩ := revisit x
  obtain ⟨v,r,t,_⟩ := revisit y
  have e : ready C b (checked (Home293.again (twiceWord w true) 3) true) ↔
      ¬ allowed C b (twiceWord w false) := by
    rw [l,g,not_not]
  refine ⟨f,fun z => (gap a).2.1 ((resolved _ _).mp z).symm,
    e.trans t.symm,e.trans (not_congr r.symm),?_⟩
  intro eqn
  have yes := (markTestsMatrix u).1
  rw [eqn,← (markTestsMatrix v).1] at yes
  have bad := yes.symm.trans (e.trans (not_congr r.symm))
  exact (fun h => bad.mp h h) (bad.mpr (fun h => bad.mp h h))

end Seeker.Track294
