/-
APF Foundation Ledger — private research, Seeker 258
name: APFSeeker_one_native_word_running_twice_runs_also_on_both_crossed_rooms
title: A common native word runs on crossed rooms whenever it runs on both originals
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 2 gauge supplement v2.14, APFOne, Arrival255, Start256, Frame257.
statement: A common native word runs on crossed rooms whenever it runs on both originals. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_IncomingGate258

set_option autoImplicit false

namespace Seeker.Gate258

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255
open Seeker.Start256

theorem mixStep {g h : Ctx} (f : Fr g h) {x y : St g} {p q : St h}
    (a : step g h f x p) (b : step g h f y q) :
    step g h f (mix x y) (mix p q) := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨s,rfl⟩ := b
  cases f with
  | grid => exact ⟨r,rfl⟩
  | marks => exact ⟨s,rfl⟩
  | knockBoth => exact ⟨trivial,rfl⟩

theorem mixWord {g h : Ctx} (w : Word Fr g h) {x y : St g} {p q : St h}
    (a : Executes step w x p) (b : Executes step w y q) :
    Executes step w (mix x y) (mix p q) := by
  induction w with
  | nil => cases a; cases b; rfl
  | cons f w ih =>
    obtain ⟨p',r,u⟩ := a
    obtain ⟨q',s,v⟩ := b
    exact ⟨_,mixStep f r s,ih u v⟩

end Seeker.Gate258
