/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_TheCommonRawTurnAndTheEarlierFieldControl
title: The actual pre-write settling and knock and the two tests of a common turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: The actual pre-write settling and knock and the two tests of a common turn. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_physical_preparation_reaches_both_original_descriptions_but_cannot_choose_the_joint_class

set_option autoImplicit false

namespace Seeker.Raw243

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242

open APFMark.Inside (Wire)
open LawsOfForm

/-- The same quarter on both headings, using exactly the native unit. -/
def turn (a : Num4) := turnInPlace uTurn a

/-- Mathematical relation to be checked for a proposed reading of a held ring. -/
def oriented (f : D → Num4) : Prop := ∀ x, f (J x) = turn (f x)

/-- Two candidate assignments of the same ordered number to two headings.
The first heading can have a fixed minus sign. Neither is a new fragment. -/
def spread (b : Bool) (x : D) : Num4 :=
  let a := signZ x.1
  let c := signZ x.2
  if b then ⟨-a,-c,a,c⟩ else ⟨a,c,a,c⟩

/-- This single wire redraws the original supplied spectator forms literally.
It is fixed before either comparison, independent of the field and of both labels. -/
noncomputable def resetWire : Wire twoModulators.dims :=
  (fun i => embed (named83.1 i),fun j => embed (named83.2 j))

noncomputable def reset : Word Fr gTwo gTwo :=
  .single (.marks (0,0) (.wire twoModulators resetWire))

def sample (k : Fin 2) := (Return.pass Return.order).append (Knock132.nativeWord k)
def sampled (k : Fin 2) (x : Room) := Knock132.after k (Return.settled x)

noncomputable def lead (k : Fin 2) :=
  ((sample k).append reset).append (FieldLap130.lap false)

noncomputable def whole (k : Fin 2) := (lead k).append Coupling.trial

noncomputable def earlier (i j : Bool) := prior (cross i j)
noncomputable def focused (i j : Bool) := CornerScalar.state (8,0) (cross i j)

end Seeker.Raw243
