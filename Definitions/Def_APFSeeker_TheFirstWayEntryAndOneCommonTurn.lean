/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_TheFirstWayEntryAndOneCommonTurn
title: Two possible first entries followed by the same drive and the same probe
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: Two possible first entries followed by the same drive and the same probe. The first registration is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_K4_actions_agree_where_the_matched_readings_separate

set_option autoImplicit false

namespace Seeker.First224

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Homes223 (ready setup turned kick)
open Seeker.Split146 (pre gain key packetKey)
open Seeker.TwoHomes145 (extra)

def early (a : Bool) :=
  (TwoHomes145.checked.append Split146.flight).append (Split146.get a)

def cut (a : Bool) (m : Memory) : Room := gain a (pre m)

def asked (a : Bool) : Word Fr gTwo gTwo := Word.single (Split146.check a)

noncomputable def five (a : Bool) : Finset (Rec gTwo) :=
  insert (packetKey a) (insert extra keys)

/-- This is the same word on both initial orders. No source index is an argument. -/
def drive (tag : Bool) :=
  ((Split146.get true).append setup).append (kick true tag)

def normalized (a : Bool) (m : Memory) := gain true (cut a m)

def finish (a tag : Bool) (m : Memory) := turned tag (ready (normalized a m))

def path (a tag : Bool) := (early a).append (drive tag)

noncomputable def used (a : Bool) := if a then five true else spent

def probe (a tag : Bool) := (path a tag).append (asked false)

/-- The one possible difference is the second way entry in the grid book. -/
def sameExcept {g : Ctx} (x y : St g) : Prop :=
  x.1.2 = y.1.2 ∧ x.2 = y.2 ∧ ∀ k, k ≠ key false → x.1.1 k = y.1.1 k

end Seeker.First224
