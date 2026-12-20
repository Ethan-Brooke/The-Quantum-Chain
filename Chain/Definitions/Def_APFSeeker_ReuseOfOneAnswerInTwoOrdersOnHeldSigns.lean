/-
APF Foundation Ledger — private research, Seeker 235
name: APFSeeker_ReuseOfOneAnswerInTwoOrdersOnHeldSigns
title: Two orders of reusing one recorded sign and a physical interchange of held interiors
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 234.
statement: Two orders of reusing one recorded sign and a physical interchange of held interiors.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_test_for_the_shared_turn_on_every_paid_pair_from_the_original_service
import Theorems.Thm_APFSeeker_every_joint_answer_remains_possible_at_every_separate_sign_on_the_same_paid_source

set_option autoImplicit false

namespace Seeker.Join235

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

/-- Read a recorded answer back with the same dictionary on both sides.
The two final answers need not be equal. Only preservation of ties is asked. -/
def regroup {A : Type} (F : Signs → Signs → A) (e : A → Signs) : Prop :=
  ∀ a b c d u v, F (e (F a b)) c = F (e (F d u)) v →
    F a (e (F b c)) = F d (e (F u v))

def origin : Signs := (false,false)

/-- Coordinate of an axial answer in the held second slot. -/
def unpack (z : GaussianInt) : Signs :=
  (decide (z.re + z.im < 0), decide (z.im - z.re < 0))

def again (diff : Bool) (a b : Signs) := unpack (result diff a b)

def swapInside : Wire twoModulators.dims :=
  (fun _ => .cross .blank,fun j => .var (2 + (j.val + 9) % 18))

def exchange : Word Fr gTwo gTwo :=
  Word.single (.marks (0,0) (.wire twoModulators swapInside))

def swapped (s : Room) : Room := (s.1,runWire twoModulators.dims swapInside s.2)

def feed (left : Bool) (s : Room) := if left then swapped s else s

def inputPair (left : Bool) (r c : Signs) : Signs × Signs :=
  if left then (r,c) else (c,r)

def second (diff left : Bool) (a b c : Signs) : GaussianInt :=
  let v := inputPair left (again diff a b) c
  result diff v.1 v.2

/-- First compare a,b, then reuse the recorded answer with c.
The witness includes the actual intermediate word, its endpoint, and both bill guards. -/
def process {C : NNReal} (hr : Respects C) (x s : Room) (diff left : Bool)
    (a b c : Signs) (w : Word Fr gTwo gTwo) (t : Room) : Prop :=
  (∃ (v u : Word Fr gTwo gTwo) (y z : Room),
    paid C hr x v y ∧ y.1 = s.1 ∧ signAt y 0 = a ∧ signAt y 1 = b ∧
    paid C hr x (v.append (recorder diff)) (finish diff y) ∧
    signAt (finish diff y) 1 = again diff a b ∧
    w = ((v.append (recorder diff)).append u).append (if left then exchange else .nil gTwo) ∧
    paid C hr x ((v.append (recorder diff)).append u) z ∧
    signAt z 0 = c ∧ signAt z 1 = signAt (finish diff y) 1 ∧ t = feed left z) ∧
  paid C hr x w t ∧ t.1 = s.1 ∧
  (signAt t 0,signAt t 1) = inputPair left (again diff a b) c ∧
  paid C hr x (w.append (recorder diff)) (finish diff t) ∧
  reading (finish diff t) = second diff left a b c

def offered (w : Word Fr gTwo gTwo) (diff : Bool) :=
  (w.append (recorder diff)).append probe

end Seeker.Join235
