/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_a_clock_step_is_unconditional_and_a_mark_dependent_guard_leaves_the_whole_room_unchanged
title: Primitive clock steps always run and the only mark-dependent guards are stationary reads
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: Primitive clock steps always run and the only mark-dependent guards are stationary reads. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_NativePathsFromTheSameGridAndTheTwoStartConnections

set_option autoImplicit false

namespace Seeker.Start256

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

theorem unconditional {g h : Ctx} (f : Fr g h) (k : g.1 ≠ h.1) (x : St g) :
    runs f x ∧ ∀ a, keptFrag a g h f = ∅ := by
  cases f with
  | marks => exact (k rfl).elim
  | knockBoth => exact (k rfl).elim
  | grid b f =>
    cases f <;> first | exact (k rfl).elim | exact ⟨trivial,fun _ => rfl⟩

theorem blindStep {g h : Ctx} (f : Fr g h)
    (hh : ∀ x x' : St g, x.1 = x'.1 → runs f x → runs f x' ∧ (act f x).1 = (act f x').1)
    {k : Ctx} {w : Word Fr h k} (e : extendable w) : extendable (.cons f w) := by
  obtain ⟨v,c,p,q⟩ := e
  refine ⟨.cons f v,?_,?_,?_⟩
  · intro a
    rw [keptByFragments,keptByFragments,c]
  · rintro x y ⟨z,r,b⟩
    exact ⟨z,r,p _ _ b⟩
  · rintro x x' y d ⟨_,⟨r,rfl⟩,b⟩
    obtain ⟨t,u⟩ := hh x x' d r
    obtain ⟨y',i,j⟩ := q _ _ _ u b
    exact ⟨y',⟨_,⟨t,rfl⟩,i⟩,j⟩

end Seeker.Start256
