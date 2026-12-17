/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_line_rule_transports_through_arbitrary_finite_sums_of_translated_inputs
title: Closure under finite horizontal superposition and the exact prediction on each reached row
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Closure under finite horizontal superposition and the exact prediction on each reached row. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_even_position_on_the_front_has_two_consecutive_pascal_readings

set_option autoImplicit false
namespace Seeker.Relay212
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
open Complex
open Seeker.Relay211 (seed)
noncomputable section

theorem slide (d : ℤ) (F : V3 → C2) :
    cRound (translate d F) = translate d (cRound F) := by
  funext q
  simp only [translate,cRound,cTick,behind,ahead,show q.x-1-2*d = q.x-2*d-1 by omega,
    show q.x+1-2*d = q.x-2*d+1 by omega]

theorem slideRead (d : ℤ) (F : V3 → C2) (k : ℕ) (t : ℤ) :
    observe (translate d F) k t = observe F k (t-d) := by
  have h : Function.Commute cRound (translate d) := fun f => slide d f
  unfold observe
  rw [h.iterate_left _ F]
  simp [translate,crossSection,mul_sub]

theorem additiveTick (i : Fin 3) (F G : V3 → C2) :
    cTick i (F+G) = cTick i F + cTick i G := by
  funext p
  apply Prod.ext <;> simp [cTick,cRelay] <;> ring

theorem addRead (F G : V3 → C2) (k : ℕ) (t : ℤ) :
    observe (F+G) k t = observe F k t + observe G k t := by
  have a (n : ℕ) : cRound^[n] (F+G) = cRound^[n] F + cRound^[n] G := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply',ih]
      unfold cRound
      rw [additiveTick,additiveTick,additiveTick]
  unfold observe
  rw [a]
  rfl

theorem shiftedLaw (d : ℤ) (v : C2) : closedLine (translate d (start v)) := by
  intro k t
  simp only [slideRead,show t-1-d = t-d-1 by omega,show t+1-d = t-d+1 by omega]
  exact pointLaw v k (t-d)

theorem sumLaw (F G : V3 → C2) (h : closedLine F) (g : closedLine G) :
    closedLine (F + G) := by
  intro k t
  simp only [addRead]
  rw [smul_add,h k t,g k t,← smul_add]
  congr 1
  abel

theorem family (xs : List (ℤ × C2)) :
    closedLine (xs.map (fun a => translate a.1 (start a.2))).sum := by
  induction xs with
  | nil =>
    have a : start 0 = 0 := by funext p; simp [start]
    simpa only [List.map_nil,List.sum_nil,a] using pointLaw 0
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    exact sumLaw _ _ (shiftedLaw x.1 x.2) ih

theorem prediction (u : Bool) (k : ℕ) (t : ℤ) :
    ((k:ℂ)+2) • measured u (k+1) t =
      (2 * I * (2*(k:ℂ)+3)) • (measured u k (t-1) + measured u k (t+1)) := by
  unfold measured land
  rw [alongRow,alongRow,alongRow]
  exact pointLaw (toC (selectRow u origin)) k t
end

end Seeker.Relay212
