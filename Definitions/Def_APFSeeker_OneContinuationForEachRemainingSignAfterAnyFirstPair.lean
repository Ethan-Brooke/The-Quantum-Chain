/-
APF Foundation Ledger — private research, Seeker 236
name: APFSeeker_OneContinuationForEachRemainingSignAfterAnyFirstPair
title: Three possible first pairs and a fixed continuation for each sign left over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 235.
statement: Three possible first pairs and a fixed continuation for each sign left over.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_two_groupings_keep_the_original_service_as_a_literal_prefix_of_all_four_histories

set_option autoImplicit false

namespace Seeker.Factor236

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235

abbrev Question := Signs → Signs → Signs → Bool

def ties {A : Type} (F : Signs → Signs → A) (T : Question) : Prop :=
  ∀ a b d e c, F a b = F d e → T a b c = T d e c

def ac (T : Question) : Question := fun a c b => T a b c
def bc (T : Question) : Question := fun b c a => T a b c

def triangle {A : Type} (F : Signs → Signs → A) (T : Question) : Prop :=
  ties F T ∧ ties F (ac T) ∧ ties F (bc T)

def sensitive (T : Question) : Prop :=
  ∃ a b c, T (spin (spin a)) b c ≠ T a b c

def fromCode (m : Bool) (u : Signs) : Signs := if m then spin u else u
def reducePair (m : Bool) (a b : Signs) := fromCode m (again m a b)
def total (a b c : Signs) := reducePair false (reducePair false a b) c
def alternating (a b c : Signs) := reducePair true a (reducePair true b c)
def evenTest : Question := fun a b c => band (total a b c)
def face (a : Signs) : Bool := a.1

def offerWire (f : Signs → Bool) : Wire twoModulators.dims :=
  (fun _ => table f,fun j => .var (2+j.val))

def ask (f : Signs → Bool) : Word Fr gTwo gTwo :=
  .cons (.marks (0,0) (.wire twoModulators (offerWire f)))
    (.single (.marks (0,0) (.read twoModulators 0)))

def answered (f : Signs → Bool) (t : Room) : Room :=
  (t.1,runWire twoModulators.dims (offerWire f) t.2)

/-- The choice of u may depend on the remaining sign, never on which
preparation gave the first record. Execution is demanded on every yes. -/
def available {C : NNReal} (hr : Respects C) (x s : Room)
    (w : Word Fr gTwo gTwo) (m : Bool) (T : Question) : Prop :=
  ∀ c, ∃ u : Word Fr gTwo gTwo, ∀ (v : Word Fr gTwo gTwo) (t : Room),
    paid C hr x (w.append v) t → t.1 = s.1 →
    let z := ((w.append v).append (recorder m)).append u
    let y := T (signAt t 0) (signAt t 1) c
    paid C hr x ((w.append v).append (recorder m)) (finish m t) ∧
    (InClass C gTwo x ⟨gTwo,z⟩ ↔ y = true) ∧ charge z = keys ∧
    (y = true → ∃ r, paid C hr x z r)

def allThree {C : NNReal} (hr : Respects C) (x s : Room)
    (w : Word Fr gTwo gTwo) (m : Bool) (T : Question) : Prop :=
  available hr x s w m T ∧ available hr x s w m (ac T) ∧ available hr x s w m (bc T)

end Seeker.Factor236
