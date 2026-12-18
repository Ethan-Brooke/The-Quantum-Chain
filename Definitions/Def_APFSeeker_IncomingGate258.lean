/-
APF Foundation Ledger — private research, Seeker 258
name: APFSeeker_IncomingGate258
title: The incoming comparison with the captured mark and the actual word before service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 2 gauge supplement v2.14, APFOne, Arrival255, Start256, Frame257.
statement: The incoming comparison with the captured mark and the actual word before service. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_admitted_arrivals_keep_opposite_signs_in_every_local_quarter_turn_frame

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

/-- Compare the sign of the incoming field with cell zero of this very room. -/
def agrees (x : Room) : Prop :=
  LawsOfForm.value (x.2.1 0) = earlierSign x.1.2

def arrive (m : Memory) (i : Bool) : Room := atTime i (captured (src m))

def lead (m : Memory) (i : Bool) : W :=
  onset.append ((watch (savedBit m)).append (pause i))

/-- Admission is at the original launch, including all prior resources. -/
def offered {g : Ctx} (C : NNReal) (m : Memory) (i : Bool) (v : Word Fr gTwo g) : Prop :=
  InClass C gTwo (src m) ⟨g,(lead m i).append v⟩

def blank {g : Ctx} (x : St g) : Prop := ∀ j, x.1.1 j = false

/-- Take the book and field from x, the complete raw mark memory from y. -/
def mix {g : Ctx} (x y : St g) : St g := (x.1,y.2)

end Seeker.Gate258
