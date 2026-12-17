/-
APF Foundation Ledger — private research, Seeker 223
name: APFSeeker_the_two_K4_actions_agree_where_the_matched_readings_separate
title: The two actual K4 operations agree where the matched histories separate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, 146 registration, 222 sign test, TwoG and JointSheets.
statement: The two actual K4 operations agree where the matched histories separate. The compensation is a chosen word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_registered_turn_matches_either_home_and_the_extra_sign_is_chosen

set_option autoImplicit false

namespace Seeker.Homes223

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)

/-- Evaluate the two actual K4 operations, with the two unit headings
sent to their quarter turns. No assumption on the incoming field. -/
theorem operations (tag : Bool) (s : Room) (p q : V3) :
    let A : APFTwoG.NumG := ⟨0,1,0,0⟩
    let B : APFTwoG.NumG := ⟨0,0,0,1⟩
    let j := toJ (s.1.2 p q)
    let y := toJ ((turned tag s).1.2 p q)
    y = APFTwoG.TwoWays.actFirst A B j ∧ y = APFTwoG.TwoWays.actSecond A B j := by
  intro A B j y
  change toJ (turnJ (s.1.2 p q)) = APFTwoG.TwoWays.actFirst A B (toJ (s.1.2 p q)) ∧
    toJ (turnJ (s.1.2 p q)) = APFTwoG.TwoWays.actSecond A B (toJ (s.1.2 p q))
  generalize s.1.2 p q = d
  constructor <;> apply Prod.ext <;> apply APFTwoG.NumG.ext <;>
    simp [A,B,toJ,toN,turnJ,turnInPlace,uTurn,qmul,
      APFTwoG.TwoWays.actFirst,APFTwoG.TwoWays.actSecond,
      APFTwoG.TwoWays.opOn,APFTwoG.TwoWays.cmul,APFTwoG.gadd]

theorem matched (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b first : Bool)
    (fits : 6 ≤ cap C gTwo) :
    let x := FirstPairRecord.start site b named83
    (∀ a, InClass C gTwo x ⟨gTwo,route first a a⟩ ∧
      Executes step (route first a a) x (turned a (ready (endpoint named83))) ∧
      (InClass C gTwo x ⟨gTwo,tested first a a⟩ ↔ 0 < reading a a)) :=
  fun a => (signChoice C hc hr b first a a fits).mpr rfl

theorem commonGrid (s : Room) : (turned true s).1 = (turned false s).1 := rfl

end Seeker.Homes223
