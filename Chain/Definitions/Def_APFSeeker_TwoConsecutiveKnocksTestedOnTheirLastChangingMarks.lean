/-
APF Foundation Ledger — private research, Seeker 185
name: APFSeeker_TwoConsecutiveKnocksTestedOnTheirLastChangingMarks
title: A fixed test on the original receiver after updates three and four
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Installed Trial150, Trace150, Timed150, Scratch150 and the original knock theorem in row 416.
statement: These words prepare the chosen ring and execute two successive knocks, checking one specified port twice on each. The calibration uses only the keeper and the same scratch mark.
-/
import Theorems.Thm_APFSeeker_the_trace_statements_for_modulator_identification
import Theorems.Thm_APFSeeker_the_result_statements_for_modulator_identification
import Theorems.Thm_APFPaper5_K1_on_Spencer_Browns_ring_the_knock_is_the_one_held_state_the_circuit_reaches_once_its_input_is_crossed_and_it_takes_four_steps_from_every_held_state

set_option autoImplicit false

namespace Seeker.Time185
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

/-- The mark still due to change between updates three and four in each phase.
    The receiver uses the phase order of Interface149. -/
def lastPort : Phase → Fin 8 := ![7,1,6,5]

noncomputable def scratch : Form := .beside marked (Pair083.named83.1 0)

noncomputable def ask (k : Fin 2) (p : Phase) (answer : Bool) : LocalWord :=
  Tap150.calibrated (j k (lastPort p)) answer scratch

def third (k : Fin 2) : LocalWord := (pre k).append (.single (tick k))

noncomputable def leg (k : Fin 2) (p : Phase) : LocalWord :=
  ((third k).append (ask k p (input p))).append
    (.cons (tick k) (ask k p (!input p)))

def startLeg (k : Fin 2) (n : ℕ) : LocalWord := serveThenSettle89.append (knocks k n)

noncomputable def pairTrial (k : Fin 2) (n : ℕ) : LocalWord :=
  ((startLeg k n).append (leg k 0)).append (leg k 1)

/-- The fixed-point query is about the installed ring at a cut, including its input. -/
def resting (k : Fin 2) (s : Room) (t : ℕ) : Prop :=
  held (context89 (cut k s t).2 k)

/-- Both positive tests are actually executable at successive cuts. -/
noncomputable def Tested (k : Fin 2) (s : Room) (p : Phase) : Prop :=
  atPhase k s p ∧
  Executes step (third k) s (cut k s 3) ∧
  Executes step (ask k p (input p)) (cut k s 3) (cut k s 3) ∧
  Executes step (.single (tick k)) (cut k s 3) (cut k s 4) ∧
  Executes step (ask k p (!input p)) (cut k s 4) (cut k s 4) ∧
  (∀ t z, Executes step (ask k p t) (cut k s 3) z ↔ t = input p ∧ z = cut k s 3) ∧
  (∀ t z, Executes step (ask k p t) (cut k s 4) z ↔ t = (!input p) ∧ z = cut k s 4) ∧
  Executes step (leg k p) s (after k s) ∧ cut k s 4 = after k s ∧
  (∀ t, resting k s t ↔ 4 ≤ t)

end Seeker.Time185
