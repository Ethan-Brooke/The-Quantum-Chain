/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_TheTwoPositiveReadsInsideTheOriginalComparison
title: The retained comparison and the two offered starts at the first knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: The retained comparison and the two offered starts at the first knock. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_two_offered_times_fit_the_original_held_comparison_but_no_fixed_word_can_follow_both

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

/-- True is immediate. False is one first-way lap. -/
def pause (now : Bool) : W := if now then .nil _ else delay

def atTime (now : Bool) (x : Room) : Room := if now then x else later x

/-- Read the already drawn cell. This word contains no test for absence. -/
def watch (equal : Bool) : W := observe (if equal then 0 else 1)

def remaining : W :=
  ((nativeWord 0).append choose).append (twiceHere.append upper)

noncomputable def resume : W := remaining.append closeWord

noncomputable def plain (now : Bool) : W := onset.append ((pause now).append resume)

/-- Reader and timing are deliberately independent parameters. -/
noncomputable def trial (equal now : Bool) : W :=
  onset.append ((watch equal).append ((pause now).append resume))

def savedBit (m : Memory) : Bool := tag (entrance m true)

def admitted (C : NNReal) (x : Room) (w : W) : Prop := InClass C gTwo x ⟨gTwo,w⟩

def receipt (C : NNReal) (hr : Respects C) (m : Memory) (i : Bool) (w : W) : Prop :=
  let x := src m
  let s := atTime i x
  delivered C hr x (pause i) s (cutAt m i) ∧
  Executes step onset x (captured x) ∧
  Executes step (pause i) (captured x) (captured s) ∧
  Executes step remaining (captured s) (endRow s) ∧
  Agree (0,0) site Seeker.Origin248.bottom (startRow s) ∧
  (high s ↔ savedBit m = i) ∧
  ∃ a : Room, Executes step focusWord (endRow s) a ∧ reaches C hr a ∧
    admitted C x w ∧ history C hr x w (ready a) keys 3

end Seeker.Start256
