/-
APF Foundation Ledger — private research, Seeker 228
name: APFSeeker_TheUnprefixedProductAndTheTwoLinkedDetectorPaths
title: The actual product word with no early make and the two first-way detector paths
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 563 target 1a, Tube038, Seeker 226 and 227.
statement: The actual product word with no early make and the two first-way detector paths. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_serving_word_returns_both_product_starts_to_the_same_tube_singlet
import Theorems.Thm_APFSeeker_only_one_side_of_the_common_linked_detector_can_write_and_both_sides_use_one_fresh_key

set_option autoImplicit false

namespace Seeker.Return228

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start rawJoint target)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer writeServe)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Price086 (bill86)
open Seeker.Coupling (trial motion cutQ twiceQ)
open Seeker.Derivation (sameWord)
open Seeker.Tube038 (seat T)
open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ tiedAt)
open APFPaper6.TwoWays (Joint2 singlet)
open APFSib.Links (tickFirstThrough tickSecondThrough)
open Seeker.Trial142 (clock tick served reached context flight)
open APFPaper6.TwoWays (firstOpen gainFirst)
open Seeker.Native142 (slice)
open Seeker.Tube226
open Seeker.Domain089 (afterService89 context89)
open APFPaper5.K1.SideAndRing (held)

def kept (b : Bool) : Joint2 :=
  if b then (⟨0,0,-4,-4⟩,⟨0,4,0,0⟩) else (⟨0,0,0,0⟩,⟨0,4,0,0⟩)
def cut (b : Bool) (m : Memory) := cutQ T (start site b m)
def made (b : Bool) (m : Memory) : Room :=
  Dispatch.shiftGrid (target site m) (onlyAtJ site site (kept b))
def keptEnd (b : Bool) (m : Memory) := ServingMotion.finish (made b m)
noncomputable def init (b : Bool) := Return227.initial b named83
noncomputable def resting (b : Bool) : Room :=
  ((made b named83).1,(afterService89 named83).2)
noncomputable def launched (b : Bool) (k : Fin 2) : Room :=
  ((made b named83).1,(served k).2)
noncomputable def fork (b : Bool) (k : Fin 2) := reached 1 (seat T (launched b k))
noncomputable def selected (b : Bool) (k : Fin 2) (a : Bool) :=
  actQO (make (loc a) a) (fork b k)
noncomputable def hit (b : Bool) (k : Fin 2) (a : Bool) : StQ gTwo :=
  out 1 (selected b k a) 5

def input (b : Bool) (p : V3) := if p = site then kept b else zeroJ
def stepOne (b : Bool) := Native142.next T 1 (input b)
def exitSide (b a : Bool) (p : V3) : Joint2 :=
  if p = loc a then gainFirst a (stepOne b (loc a)) else zeroJ

end Seeker.Return228
