/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 155
name: APFSeeker_the_current_statements_for_centre_charge_and_field_readings
title: Current in the centre charge and field readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 155, Current155.lean and its original source and build records.
statement: On the two actual flight fields the unnormalised integrated inward weight at the receiver is 512 or zero respectively. The remote writer has its native positive guard on exactly the first of these values on this two-point domain.
-/
import Definitions.Def_APFSeeker_TheCurrentForCentreChargeAndFieldReadings

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2 jweight)

open APFPaper6.TwoWaysGrid (JField swapJ tickFirst tickSecond)

open APFPaper6.MarkGrid (ahead behind)

open Seeker.Dispatch (Room)

open Seeker.FieldLap130 (afterLap)

open Seeker.Route153 (arrival)

open Seeker.TwoHomes145 (remote)

namespace Seeker.Current155

theorem outgoing (J : Joint2) : outPlus J + outMinus J = 2 * jweight J := by
  unfold outPlus outMinus forward backward jweight
  linarith only [APFOne.Quarter.the_relay_weighs_twice J.1, APFOne.Quarter.the_relay_weighs_twice J.2]

theorem incomingWeight (t : Tick) (F : JField) (p q : V3) :
    jweight (applyTick t F p q) = (incoming t F p q).1 + (incoming t F p q).2 := by
  rcases t with ⟨w,k⟩
  cases w <;>
    simp only [applyTick, incoming, slice, place, Bool.false_eq_true, if_false, if_true,
      tickFirst, tickSecond, swapJ, MarkGrid.tickField, jweight,
      weight, outPlus, outMinus, forward, backward] <;> ring

/-- Exact integer balance across the boundary of one pair of places. Each native
relay doubles raw weight; dividing the t-th state by 2^t gives ordinary balance. -/
theorem balance (t : Tick) (F : JField) (p q : V3) :
    jweight (applyTick t F p q) = 2 * jweight (F p q) + netIn t F p q := by
  rw [incomingWeight, netIn, outgoing]
  rcases t with ⟨w,k⟩
  cases w <;> simp [slice,place, APFOne.Quarter.jweight_swapJ]

theorem finiteBalance (ts : List Tick) (F : JField) (p q : V3) :
    jweight (evolve ts F p q) = 2 ^ ts.length * jweight (F p q) + integrated ts F p q := by
  induction ts generalizing F with
  | nil => simp [evolve,integrated]
  | cons t rest ih =>
    rw [evolve, ih, balance, integrated, List.length_cons, pow_succ]
    ring

theorem evolveAppend (a b : List Tick) (F : JField) : evolve (a ++ b) F = evolve b (evolve a F) := by
  induction a generalizing F with
  | nil => rfl
  | cons t rest ih => exact ih (applyTick t F)

theorem lapField (k : Bool) (s : Room) : evolve (ticks k) s.1.2 = (afterLap k s).1.2 := by
  cases k <;> rfl

theorem flightField (k : Bool) (s : Room) : evolve (wordTicks k) s.1.2 = (arrival k s).1.2 := by
  simp only [wordTicks, evolveAppend, lapField, arrival]

/-- Both source cuts have exactly zero joint at the receiver before the flight. -/
theorem emptyArrivalSite (n : Fin 4) (t : Bool) :
    (Signal152.before n t).1.2 remote remote = TwoWaysGrid.zeroJ := by
  rw [FarSignal152.launchGrid]
  change APFOne.CornerScalar.joint (0,-4) (TwoWaysGrid.onlyAtJ APFOne.TicksBeforePair.site APFOne.TicksBeforePair.site TwoWays.singlet remote remote) = _
  rw [TwoWaysGrid.onlyAtJ,if_neg (by simp [show remote ≠ APFOne.TicksBeforePair.site by decide])]
  rfl

/-- On the two actual flight fields the unnormalised integrated inward weight
at the receiver is 512 or zero respectively. The remote writer has its native
positive guard on exactly the first of these values on this two-point domain. -/
theorem delivered (n : Fin 4) (k : Bool) :
    let s := Signal152.before n k
    let total := integrated (wordTicks k) s.1.2 remote remote
    total = (if k then 0 else 512) ∧
      (APFOne.runs (APFOne.TurnWriter.writer remote) (arrival k s) ↔ total ≠ 0) := by
  dsimp only
  have eqn := finiteBalance (wordTicks k) (Signal152.before n k).1.2 remote remote
  rw [flightField, emptyArrivalSite] at eqn
  have zero : jweight TwoWaysGrid.zeroJ = 0 := rfl
  rw [zero, mul_zero, zero_add] at eqn
  rw [← eqn, Route153.writerIff _ _ (FarSignal152.launchGrid n k)]
  cases k with
  | false => rw [Route153.bright _ (FarSignal152.launchGrid n false)]; decide
  | true => rw [Route153.dark _ (FarSignal152.launchGrid n true) remote]; decide

end Seeker.Current155
