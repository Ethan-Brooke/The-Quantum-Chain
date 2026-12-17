/-
APF Foundation Ledger — private research, Seeker 245
name: APFSeeker_TheCommonSweepOfTheTwoKnockWindowsOnTheOriginalTrial
title: A fixed word of held comparisons and real coupled turns before the original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242, Raw243 and Loader244.
statement: A fixed word of held comparisons and real coupled turns before the original service. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_shifted_window_can_be_supplied_but_cannot_be_loaded_from_the_same_prepared_trial
import Theorems.Thm_APFSeeker_different_raw_memories_cannot_control_the_one_tick_answer_on_a_shared_incoming_grid

set_option autoImplicit false

namespace Seeker.Past245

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
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)
open Seeker.Loader244 (inlet demand light full)
open Seeker.Knock132 (afterMem nativeWord after)

abbrev W := Word Fr gTwo gTwo
abbrev View := D × D × JField
def stable (s : Room) := ∀ j, held (context89 s.2 j)
def view (s : Room) : View := (readD (context89 s.2 0), readD (context89 s.2 1), s.1.2)
def pairRead (x y : D) := pairOf (headings x y) (headings (rev x) y)
def correct (v : View) : Prop := v.2.2 = inlet (pairRead v.1 v.2.1)
def spin (v : View) : View := (J v.1, J v.2.1, turnField v.2.2)
def slide (v : View) : View := (J v.1,v.2)
def cycleOf (f : View → View) (s : View) (a : View) :=
  a = s ∨ a = f s ∨ a = f (f s) ∨ a = f (f (f s))

def twiceHere : W := (nativeWord 0).append (nativeWord 0)
def coupled : W := .single (.knockBoth (0,0))
def beat : W := twiceHere.append (twiceHere.append coupled)
def four (w : W) := w.append (w.append (w.append w))
def rowWord : W := (four beat).append (nativeWord 0)
def sweep : W := four rowWord
def walk : W := (Return.pass Return.order).append sweep
noncomputable def closeWord : W := reset.append ((FieldLap130.lap false).append Coupling.trial)
noncomputable def whole : W := walk.append closeWord

/-- The two number evaluations refer to the same physical prefix of this execution. -/
def seen (w : W) (s t : Room) (v : View) : Prop :=
  ∃ (a b : W) (u z : Room), w = a.append (twiceHere.append b) ∧
    Executes step a s u ∧ stable u ∧ view u = v ∧
    Executes step twiceHere u z ∧ z.1 = u.1 ∧ stable z ∧
    pairOf (native u.2) (native z.2) = pairRead v.1 v.2.1 ∧ Executes step b z t

def visits (w : W) (f : View → View) (l : View → View → Prop) : Prop :=
  charge w ⊆ keys ∧ ∀ s, stable s → ∃ t, Executes step w s t ∧ stable t ∧
    view t = f (view s) ∧ t.1.1 = s.1.1 ∧ ∀ v, l (view s) v → seen w s t v

def allFour (f : View → View) (l : View → View → Prop) (s a : View) :=
  ∃ x, cycleOf f s x ∧ l x a

def menu (s a : View) := allFour slide (cycleOf spin) s a

def hit (w : W) (s t : Room) : Prop :=
  ∃ (a b : W) (u z : Room), w = a.append (twiceHere.append b) ∧
    Executes step a s u ∧ stable u ∧ Executes step twiceHere u z ∧ z.1 = u.1 ∧ stable z ∧
    u.1.2 = inlet (pairOf (native u.2) (native z.2)) ∧ Executes step b z t

end Seeker.Past245
