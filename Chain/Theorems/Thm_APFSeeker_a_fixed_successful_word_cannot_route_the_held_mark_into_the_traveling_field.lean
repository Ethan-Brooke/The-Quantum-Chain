/-
APF Foundation Ledger — private research, Seeker 226
name: APFSeeker_a_fixed_successful_word_cannot_route_the_held_mark_into_the_traveling_field
title: Switching the marks between two successful starts switches just the final marks of that same process
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, Sib 559, TrialField140, Trial142, Seeker 225.
statement: Switching the marks between two successful starts switches just the final marks of that same process. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoLinksAndOneCommonDetectorAfterOriginalService

set_option autoImplicit false

namespace Seeker.Link226

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open APFOne.TubeForm (tubeFormLinks)
open APFSib.Undoing (nudgedTube)
open Seeker.TrialField140 (liftRoom setFirst)
open Seeker.Trial142 (served reached context flight)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Price086 (bill86)
open APFPaper6.TwoWaysGrid (JField zeroJ)

theorem crossedStep {g h : Ctx} (f : Fr g h) {x y : St g} {r s : St h}
    (u : step g h f x r) (v : step g h f y s) :
    step g h f (x.1,y.2) (r.1,s.2) := by
  obtain ⟨a,rfl⟩ := u
  obtain ⟨b,rfl⟩ := v
  cases f with
  | grid => exact ⟨a,rfl⟩
  | marks => exact ⟨b,rfl⟩
  | knockBoth => exact ⟨trivial,rfl⟩

theorem crossed {g h : Ctx} (w : Word Fr g h) {x y : St g} {r s : St h}
    (u : Executes step w x r) (v : Executes step w y s) :
    Executes step w (x.1,y.2) (r.1,s.2) := by
  induction w with
  | nil => cases u; cases v; rfl
  | cons f w ih =>
    obtain ⟨_,a,b⟩ := u
    obtain ⟨_,c,d⟩ := v
    exact ⟨_,crossedStep f a c,ih b d⟩

theorem sameOutput {g h : Ctx} (w : Word Fr g h) {x y : St g} {r s : St h}
    (same : x.1 = y.1) (u : Executes step w x r) (v : Executes step w y s) :
    r.1 = s.1 := by
  induction w with
  | nil => cases u; cases v; exact same
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,a⟩ := u
    obtain ⟨_,⟨_,rfl⟩,b⟩ := v
    apply ih _ a b
    cases f with
    | grid _ q => exact congrArg (TiedGrid.act q) same
    | marks => exact same
    | knockBoth => exact congrArg (fun t : TiedGrid.St => (t.1,turnField t.2)) same

theorem linkedSame {g h : Ctx} (w : Word Fr g h) {x y : StQ g} {r s : StQ h}
    (same : x.1 = y.1) (u : Executes stepQO w x r) (v : Executes stepQO w y s) :
    r.1 = s.1 := by
  induction w with
  | nil => cases u; cases v; exact same
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,a⟩ := u
    obtain ⟨_,⟨_,rfl⟩,b⟩ := v
    apply ih _ a b
    cases f with
    | grid _ q => exact congrArg (actQ q) same
    | marks => exact same
    | knockBoth => exact congrArg (fun t : SQ => ((t.1.1,turnField t.1.2),t.2)) same

end Seeker.Link226
