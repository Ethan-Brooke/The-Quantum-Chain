/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_TheSecondWayReflectionWithAQuarterTurnAndThePermittedContacts
title: The second clock reflection combined with a quarter turn compares two reached fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: The second clock reflection combined with a quarter turn compares two reached fields. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_make_moved_across_the_fixed_filter_and_service_changes_the_available_future
import Theorems.Thm_APFSeeker_the_original_opposed_output_and_the_lower_contact_separate_exactly_the_diagonal_difference

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)

/-- Add the quarter turn of the second row argument to the first argument. -/
def plusI (u v : Num4) : Num4 :=
  ⟨u.r-v.x,u.x+v.r,u.y-v.z,u.z+v.y⟩

def blend (a : Fin 3) (f : V3 → Num4) (q : V3) : Num4 :=
  plusI (f q) (reflectAt a f q)

/-- A mathematical comparison on fields. No new fragment is introduced. -/
def mix (a : Fin 3) (F : JField) : JField := fun p q =>
  (blend a (fun r => (F p r).1) q, blend a (fun r => (F p r).2) q)

/-- Any contact on the first way, any mark address, and the original pair address. -/
def allowed : Rec gTwo → Prop
  | .inr _ => True
  | .inl (.inl k) => k.1 = true
  | .inl (.inr k) => Sum.inr k = (TiedGrid.pairRec (0,0) site false : TiedGrid.Rc)

def inside (s : Finset (Rec gTwo)) : Prop := ∀ r ∈ s, allowed r

def related {g : Ctx} (a : Fin 3) (x y : St g) : Prop :=
  x.1.1 = y.1.1 ∧ x.2 = y.2 ∧ mix a x.1.2 = y.1.2

end Seeker.Contact272
