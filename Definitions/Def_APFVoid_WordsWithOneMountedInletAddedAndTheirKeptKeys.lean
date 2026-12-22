/-
name: APFVoid_WordsWithOneMountedInletAddedAndTheirKeptKeys
title: Words with one mounted inlet added, and their kept keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. Op, stepX, nativeThen: the native fragments with the inlet, how they run, and a native word put before.
 2. fee, finishWord: the kept keys of such a word, and the whole trial.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSettingReadFromTheDisplayAndTheWordsThatShowIt
import Theorems.Thm_APFVoid_one_calibration_from_any_memory_and_nought_to_three_knocks_of_the_first_ring_set_the_mounted_inlet

set_option autoImplicit false

namespace Astra.InletTrial093

open APFPaper1.Continuation APFPaper6 APFOne

open TurnWriter (writer)

open TicksBeforePair (site)

open OccupiedFlight (charge charge_append)

open TwoWaysGrid (zeroJ)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open Seeker.Lineage091 (atSix91)

open Seeker.Ports093 (port93)

open Astra.PortFlight093 Astra.PortDelivery093 Astra.PortSettings093

open Astra.InletRelay093 (Setting drive route goalField amplitude)

open Astra.InletControl093 (handoff command panel stage setting)

/-- Separate apparatus model. The sole new instruction is a fixed actuator
    driven by the incoming mark display. No setting is passed to it. -/
inductive Op : Ctx → Ctx → Type where
  | old {g h : Ctx} (f : Fr g h) : Op g h
  | inlet : Op gTwo gTwo

def stepX : (g h : Ctx) → Op g h → St g → St h → Prop
  | _,_,.old f,x,y => step _ _ f x y
  | _,_,.inlet,x,y => y = handoff x

def nativeThen {g h k : Ctx} (w : Word Fr g h) (v : Word Op h k) : Word Op g k :=
  match w with
  | .nil _ => v
  | .cons f t => .cons (.old f) (nativeThen t v)

noncomputable def fee (D : Finset (Rec gTwo)) : {g h : Ctx} → Word Op g h → Finset (Rec gTwo)
  | _,_,.nil _ => ∅
  | _,_,.cons (.old f) w => keptFrag gTwo _ _ f ∪ fee D w
  | _,_,.cons .inlet w => D ∪ fee D w

noncomputable def finishWord (w : LocalWord) : Word Op gTwo gTwo :=
  nativeThen w (.cons .inlet (nativeThen sameWord.val.2 (.nil _)))

end Astra.InletTrial093
