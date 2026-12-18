/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_NativePathsFromTheSameGridAndTheTwoStartConnections
title: Native words at a common grid and the admissible connections between positive reads and starts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: Native words at a common grid and the admissible connections between positive reads and starts. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoPositiveReadsInsideTheOriginalComparison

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

/-- The mark component may vary freely. The grid includes the whole book. -/
def insensitive {g h : Ctx} (w : Word Fr g h) : Prop :=
  ∀ (x x' : St g) (y : St h), x.1 = x'.1 → Executes step w x y →
    ∃ y', Executes step w x' y' ∧ y.1 = y'.1

def extendable {g h : Ctx} (w : Word Fr g h) : Prop :=
  ∃ v : Word Fr g h, (∀ a : Ctx, keptByFragments keptFrag a v = keptByFragments keptFrag a w) ∧
    (∀ x y, Executes step w x y → Executes step v x y) ∧ insensitive v

/-- R lists offers only. Admission and both comparisons are tested on the original room. -/
def correct (C : NNReal) (R : Bool → Bool → Prop) : Prop :=
  ∀ d e : D,
    let m := canonical97 d e
    (∃ b i, R b i ∧ admitted C (src m) (trial b i)) ∧
    ∀ b i, R b i → admitted C (src m) (trial b i) → bothRows (atTime i (src m))

def quiet (w : W) : Prop := ∀ s, ∃ t, paidRun w s t

noncomputable def longer (p : W) (i : Bool) : W :=
  p.append ((pause i).append resume)

end Seeker.Start256
