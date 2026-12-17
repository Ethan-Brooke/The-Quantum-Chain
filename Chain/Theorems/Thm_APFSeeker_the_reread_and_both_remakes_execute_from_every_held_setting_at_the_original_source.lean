/-
APF Foundation Ledger — private research, Seeker 208
name: APFSeeker_the_reread_and_both_remakes_execute_from_every_held_setting_at_the_original_source
title: The three unguarded choices from the same original seven key cut keep every literal mark through the return
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original OneWorld word rules, Seeker 138, 150, 173, 204, 205 and 207.
statement: The three unguarded choices from the same original seven key cut keep every literal mark through the return. The physical application uses the supplied original receiver only. Each alternative is a separately offered word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoPositiveRingOffersBeforeTheCommonRereadOrRemake

set_option autoImplicit false

namespace Seeker.Route208

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open Seeker.Mass207
open Seeker.Contact (Memory)

theorem replaceMarks {g h : Ctx} (w : Word Fr g h) (pureGrid : justGrid w = true)
    {x : St g} {z : St h} (e : Executes step w x z)
    (m : APFMark.Words.St g.2) (n : APFMark.Words.St h.2) (eq : HEq m n) :
    Executes step w (x.1,m) (z.1,n) := by
  induction w with
  | nil =>
    subst z
    rw [eq_of_heq eq]
    rfl
  | cons f u ih =>
    obtain ⟨p,hf,r⟩ := e
    obtain ⟨h,j⟩ := Bool.and_eq_true _ _ |>.mp pureGrid
    cases f with
    | marks => exact False.elim (Bool.false_ne_true h)
    | knockBoth => exact False.elim (Bool.false_ne_true h)
    | grid b f =>
      obtain ⟨run,rfl⟩ := hf
      exact ⟨_,⟨run,rfl⟩,ih j r m n eq⟩

theorem sourceRun {s : Bool} (r : Executes step Coupling.trial (launch s) s0) :
    Executes step lead (launch s) source :=
  (executes_append step _ _ _ _).mpr ⟨_,initial r,startedRun⟩

theorem earlyRun {s : Bool} (r : Executes step Coupling.trial (launch s) s0) (a : Pair) :
    Executes step (earlyLoad a) (launch s) (prepared a source) :=
  (executes_append step _ _ _ _).mpr ⟨_,sourceRun r,runsWire _ _⟩

theorem allRoutes (a : Pair) (b : Option Bool) :
    Executes step (pass b) (prepared a source) (prepared a (arrival b)) := by
  have k : justGrid (pass b) = true := by rcases b with _|(_|_) <;> rfl
  have v : Executes step (pass b) source (arrival b) :=
    (executes_append step _ _ _ _).mpr ⟨_,betweenRun b,repeatBoth b⟩
  exact replaceMarks _ k v _ _ HEq.rfl

theorem holdReturn (a : Pair) (b : Option Bool) :
    Executes step combine (prepared a (arrival b)) (prepared a (finishAt (near b))) :=
  replaceMarks _ rfl (combined b) _ _ HEq.rfl

theorem litHub (a : Pair) :
    Executes step detect (prepared a (finishAt 96)) (prepared a registered) :=
  replaceMarks _ rfl onHub _ _ HEq.rfl

theorem stillOpen (a : Pair) (b : Option Bool) :
    (∃ y, Executes step detect (prepared a (finishAt (near b))) y) ↔ b = none := by
  constructor
  · rintro ⟨_,_,⟨run,_⟩,_⟩
    exact (signalIff b).mp run
  · rintro rfl
    exact ⟨_,litHub a⟩

theorem routeEnd {s : Bool} (r : Executes step Coupling.trial (launch s) s0) (a : Pair)
    (b : Option Bool) :
    Executes step (unguarded a b) (launch s) (prepared a (arrival b)) :=
  (executes_append step _ _ _ _).mpr ⟨_,earlyRun r a,allRoutes a b⟩

theorem returnEnd {s : Bool} (r : Executes step Coupling.trial (launch s) s0) (a : Pair)
    (b : Option Bool) :
    Executes step (returning a b) (launch s) (prepared a (finishAt (near b))) :=
  (executes_append step _ _ _ _).mpr ⟨_,routeEnd r a b,holdReturn a b⟩

end Seeker.Route208
