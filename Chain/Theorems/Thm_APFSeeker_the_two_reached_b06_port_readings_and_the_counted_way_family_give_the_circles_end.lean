/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 136
name: APFSeeker_the_two_reached_b06_port_readings_and_the_counted_way_family_give_the_circles_end
title: The original B06 port readings supply the numerical crossing and counted family for the circle
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 136. Sib message 391, R177, the two original B06 port settings, the four-lap field formula and the native route census in Seeker 134.
statement: The actual two port readings and the original oriented census give the circle endpoint for any additive fit. On the specified field family the native flight has an explicit multiplicative response for every Gaussian input. The mirror and abstract run list belong to the circle conclusion.
-/
import Theorems.Thm_APFSeeker_the_circles_end_at_seeker_134s_port_a_crossing_giving_the_two_measured_responses_is_multiplication_by_minus_32_minus_96i_and_meets_every_premise_of_r177s_end
import Theorems.Thm_APFSeeker_one_counted_four_lap_crossing_has_both_phase_responses_on_the_original_prepared_receiver

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge)
open APFOccupant.AnyRings APFOccupant.Crossings APFOriented
open Seeker.NativeFlight134 (endRoom number)
open Seeker.RouteCount134 (oriented census)
open Seeker.Match128 (finished)
open Seeker.Pair083 (named83)

namespace Seeker.PortCircle136

theorem family :
    oriented census = (fun v => if v = (0,false,true) then (32 : ℤ)
      else if v = (0,true,true) then 64 else 0) := by
  obtain ⟨_,ft,tt,_⟩ := RouteCount134.sourceCount
  funext v
  obtain ⟨j,a,b⟩ := v
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  cases a <;> cases b <;> simp [oriented,ft,tt]

theorem reached (f : GaussianInt →+ GaussianInt)
    (h : f ⟨8,-8⟩ = number (Field134.port (endRoom (finished false named83)).1.2))
    (ht : f ⟨8,8⟩ = number (Field134.port (endRoom (act knock (finished false named83))).1.2)) :
    (∀ z, (f (iG * z)).norm = (f z).norm) ∧ f 1 = numN (oriented census) 0 ∧
      DenseRange (fun w : List (Unit × Bool) => turnOf (runNum (fun _ => f) (starRingEnd GaussianInt) w)) := by
  rw [family]
  apply APFSib.TheCircleAtThePort.the_circles_end_at_the_port
  · exact h.trans (congrArg number CountedCrossing134.measuredPair.1)
  · exact ht.trans (congrArg number CountedCrossing134.turnedPair.1)

theorem encodedPort (z : GaussianInt) :
    number (Field134.port (Field134.out (Field134.input z.re z.im (-z.im) z.re))) =
      (⟨-32,-96⟩ : GaussianInt) * z := by
  rw [(Field134.encoded z.re z.im).1]
  apply Zsqrtd.ext <;> dsimp [number]
  all_goals ring

theorem encodedCircle :
    let f : GaussianInt →+ GaussianInt := AddMonoidHom.mulLeft ⟨-32,-96⟩
    (∀ z : GaussianInt, number (Field134.port (Field134.out (Field134.input z.re z.im (-z.im) z.re))) = f z) ∧
      (∀ z, (f (iG * z)).norm = (f z).norm) ∧ f 1 = numN (oriented census) 0 ∧
      DenseRange (fun w : List (Unit × Bool) => turnOf (runNum (fun _ => f) (starRingEnd GaussianInt) w)) := by
  intro f
  refine ⟨encodedPort,reached f ?_ ?_⟩
  · rw [CountedCrossing134.measuredPair.1]
    decide
  · rw [CountedCrossing134.turnedPair.1]
    decide


/-- The numerical end together with the actual original service and complete paid flight
for either selected preparation. The abstract run list only occurs in the last clause. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (turn : Bool) :
    let k : ℕ := if turn then 1 else 0
    let x := FirstPairRecord.start APFOne.TicksBeforePair.site false named83
    let y := finished false named83
    let z := endRoom ((act knock)^[k] y)
    let w := (Match128.word.append (Knock370.word k)).append NativeFlight134.flight
    let q : GaussianInt := if turn then ⟨8,8⟩ else ⟨8,-8⟩
    let f : GaussianInt →+ GaussianInt := AddMonoidHom.mulLeft ⟨-32,-96⟩
    (⟨gTwo,alignTwo C hr APFOne.TicksBeforePair.site⟩ ∈ actualJointTwo C hr APFOne.TicksBeforePair.site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr APFOne.TicksBeforePair.site).carried ∧
    Executes step Derivation.sameWord.val.2 (Match128.prepared false named83) y ∧
    InClass C gTwo (Match128.prepared false named83) Derivation.sameWord.val ∧
    charge Derivation.sameWord.val.2 = Dispatch.keys ∧
    Return.satisfies C hr y ∧ Executes step w x z ∧ Return.satisfies C hr z ∧
    charge w = insert Match128.key Dispatch.keys ∧ (∀ ε, Price086.bill86 ε w = 4 * ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (insert Match128.key Dispatch.keys ∪ charge u) ≤ cap C gTwo) ∧
    number (Field134.port z.1.2) = f q ∧ f 1 = numN (oriented census) 0 ∧
    DenseRange (fun a : List (Unit × Bool) => turnOf (runNum (fun _ => f) (starRingEnd GaussianInt) a)) := by
  intro k x y z w q f
  obtain ⟨own,mem,svc,ad,task,_,_,_,ran,met,three,four,price,fit,future,gain,atPort,_⟩ :=
    CountedCrossing134.named C hc hr turn
  exact ⟨own,mem,svc,ad,three,task,ran,met,four,price,fit,@future,
    atPort.trans (congrArg (fun a => a * q) gain),encodedCircle.2.2.1,encodedCircle.2.2.2⟩

end Seeker.PortCircle136
