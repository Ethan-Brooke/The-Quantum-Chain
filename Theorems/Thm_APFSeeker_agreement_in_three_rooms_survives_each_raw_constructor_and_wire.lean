/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_agreement_in_three_rooms_survives_each_raw_constructor_and_wire
title: Literal agreement propagates through all three kinds of native fragment and every common executed continuation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: Literal agreement propagates through all three kinds of native fragment and every common executed continuation.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Definitions.Def_APFSeeker_ThreeRoomsAndRawAgreement

set_option autoImplicit false

namespace Seeker.Keep233

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232

open APFMark.Inside (drawCell knockFirstWire knockSecondWire)
open APFMark.Wired (each_knock_is_one_wire_of_the_context_of_two)

theorem drawPins {d : Nat × Nat} {a b c : APFMark.Listed.St d} (h : pins a b c) (u : Expr) :
    pin (drawCell d a u) (drawCell d b u) (drawCell d c u) := by
  induction u with
  | blank => exact fun _ => rfl
  | var n =>
    simp only [drawCell]
    split
    · exact h.1 _
    · split
      · exact h.2 _
      · exact fun _ => rfl
  | cross u ih =>
    simp only [pin,drawCell,Form.cross.injEq]
    exact ih
  | beside u v i j =>
    simp only [pin,drawCell,Form.beside.injEq]
    exact fun e => ⟨i e.1,j e.2⟩

theorem wirePins {d : Nat × Nat} {a b c : APFMark.Listed.St d} (h : pins a b c) (w : Wire d) :
    pins (runWire d w a) (runWire d w b) (runWire d w c) :=
  ⟨fun i => drawPins h (w.1 i), fun j => drawPins h (w.2 j)⟩

theorem move {g t : Ctx} (f : Fr g t) (x y z : St g) (h : triangle x y z) :
    triangle (act f x) (act f y) (act f z) := by
  obtain ⟨p,q,r⟩ := h
  cases f with
  | grid b u =>
    exact ⟨congrArg (APFPaper6.TiedGrid.act u) p, congrArg (APFPaper6.TiedGrid.act u) q,r⟩
  | marks a u =>
    cases u with
    | read => exact ⟨p,q,r⟩
    | wire w => exact ⟨p,q,wirePins r w⟩
  | knockBoth a =>
    have t := wirePins (wirePins r knockSecondWire) knockFirstWire
    simp only [(each_knock_is_one_wire_of_the_context_of_two _).1,
      (each_knock_is_one_wire_of_the_context_of_two _).2] at t
    exact ⟨congrArg (fun v => (v.1,turnField v.2)) p,
      congrArg (fun v => (v.1,turnField v.2)) q,t⟩

theorem common {g t : Ctx} (w : Word Fr g t) (x y z : St g) (a b c : St t)
    (h : triangle x y z) (e : Executes step w x a) (f : Executes step w y b)
    (k : Executes step w z c) : triangle a b c := by
  induction w with
  | nil =>
    change x = a at e
    change y = b at f
    change z = c at k
    exact e ▸ f ▸ k ▸ h
  | cons u w ih =>
    obtain ⟨_,⟨_,rfl⟩,p⟩ := e
    obtain ⟨_,⟨_,rfl⟩,q⟩ := f
    obtain ⟨_,⟨_,rfl⟩,r⟩ := k
    exact ih _ _ _ _ _ _ (move u x y z h) p q r

theorem coincide {g : Ctx} {a c : St g} (h : triangle a a c) : c = a :=
  Prod.ext h.2.1 (Prod.ext (funext fun i => h.2.2.1 i rfl) (funext fun i => h.2.2.2 i rfl))

end Seeker.Keep233
