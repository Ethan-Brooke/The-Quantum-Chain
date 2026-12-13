/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 154
name: APFSeeker_the_fiber_statements_for_local_frames_and_port_readings
title: Fiber in the local frames and port readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 154, Fiber154.lean and its original source and build records.
statement: Operational nonseparation on the two supplied launches, with the same successful word, its reached finish, full carried task and future-prefix accounting on each run.
-/
import Theorems.Thm_APFSeeker_the_global_read_statements_for_oriented_square_readings
import Theorems.Thm_APFOne_in_the_quarter_turn_one_world_no_turn_changes_a_loop_count_and_a_loop_of_any_count_but_nought_is_seen_by_what_can_follow

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.Quarter APFPaper6.TurnRule3

namespace Seeker.Fiber154

/-- The 143 observation includes both earlier cut records and the final book and mark memory. -/
theorem sameReading (b : Bool) (k : Fin 2) :
    GlobalRead143.readings b k false = GlobalRead143.readings b k true := by
  classical
  by_contra h
  apply GlobalRead143.noAbsolute b k
  refine ⟨fun v => if v = GlobalRead143.readings b k false then Square143.sign false
    else Square143.sign true, ?_⟩
  rintro (_ | _)
  · simp
  · simp [Ne.symm h]

private theorem firstLoop {c : Ctx} (x : StQ c) (turns : List (Bool × (V3 → ZMod 4)))
    (i j : Fin 3) (p : V3) :
    loopCount (turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) x).1.2.1 i j p =
      loopCount x.1.2.1 i j p := by
  induction turns with
  | nil => rfl
  | cons wg rest ih =>
    rw [List.foldr_cons]
    let previous := rest.foldr (fun v y => gaugeQO v.1 v.2 y) x
    change loopCount (gaugeQ wg.1 wg.2 previous.1).2.1 i j p = _
    rw [(no_turn_changes_a_loop_count wg.1 wg.2 previous.1 i j p).1]
    exact ih

/-- Arbitrary local phase conventions on either way preserve the oriented square.
Both presented native link tables can run the lower detector word at capacity five. -/
theorem distinctOrbits (b : Bool) (turns : List (Bool × (V3 → ZMod 4))) :
    turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (Trial143.launch (Global143.links false) b) ≠
      Trial143.launch (Global143.links true) b := by
  intro eq
  have flux := firstLoop (Trial143.launch (Global143.links false) b) turns 0 1 ⟨0,2,3⟩
  rw [eq] at flux
  change Incidence139.squareFlux (Global143.links true) 2 (0,2,3) =
    Incidence139.squareFlux (Global143.links false) 2 (0,2,3) at flux
  rw [Global143.counts,Global143.counts] at flux
  exact (by decide : ¬ (-APFOne.TubesInSpace.tubeFlux 2 (0,2,3) : ZMod 4) =
    APFOne.TubesInSpace.tubeFlux 2 (0,2,3)) flux

/-- Operational nonseparation on the two supplied launches, with the same successful
word, its reached finish, full carried task and future-prefix accounting on each run. -/
theorem measuredFiber (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (budget : 5 ≤ cap C gTwo)
    (b : Bool) (k : Fin 2) :
    GlobalRead143.readings b k false = GlobalRead143.readings b k true ∧
    (¬ ∃ turns : List (Bool × (V3 → ZMod 4)),
      turns.foldr (fun wg y => gaugeQO wg.1 wg.2 y) (Trial143.launch (Global143.links false) b) =
        Trial143.launch (Global143.links true) b) ∧
    ∀ neg : Bool,
      let L := Global143.links neg
      let x := Trial143.launch L b
      let w := Word143.full k false
      let y := Word143.terminal (Trial143.serviceEnd L k) false
      HeldGrid138.OriginalRun C hr b k ∧ Executes stepQO w x y ∧ InClassQO C gTwo x ⟨gTwo,w⟩ ∧
      (∀ ε : NNReal, Price086.bill86 ε w = 5*ε) ∧ Return.satisfies C hr (y.1.1,y.2) ∧
      y.1.1.1 PlanarTrial142.pickKey = true ∧ y.1.1.1 (Word143.key false) = true ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,w.append u⟩ ↔
        (∃ z, Executes stepQO u y z) ∧
          calibration gTwo (Word143.paid false ∪ OccupiedFlight.charge u) ≤ cap C gTwo := by
  refine ⟨sameReading b k, fun ⟨turns, eq⟩ => distinctOrbits b turns eq, fun neg => ?_⟩
  exact (GlobalRead143.uniformTrial C hc hr budget b neg k).2.2.2

end Seeker.Fiber154
