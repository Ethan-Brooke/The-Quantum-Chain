/-
APF Foundation Ledger — private research, Seeker 277
name: APFSeeker_TwoOrderedHeadingsAndOneFixedReadOnTheServedPair
title: Two orders of the heading and its transported action on the two settled rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, rows 1031, 1796 to 1801, 2628 and 2990, Sib's covariance packet 175b0482.
statement: Two orders of the heading and its transported action on the two settled rings. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_trial_supports_the_frame_and_both_endpoint_readings

set_option autoImplicit false

namespace Seeker.Axes277

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194

/-- J takes (u,v) to (-v,u) on the two held sign pairs. -/
def jPhase (a : Pair) : Pair := (a.2 + 2, a.1)

/-- I takes (u,v) to (-i v,-i u). -/
def iPhase (a : Pair) : Pair := (a.2 + 3, a.1 + 3)

/-- K takes (u,v) to (-i u,i v). -/
def kPhase (a : Pair) : Pair := (a.1 + 3, a.2 + 1)

def jPath (w : LocalWord) : LocalWord :=
  ((w.append exchangeWord).append (nativeWord 0)).append (nativeWord 0)

def jRoom (s : Room) : Room := after 0 (after 0 (exchangeRoom s))

/-- Seven forward frames give the inverse on the held pair. -/
def iPath (w : LocalWord) : LocalWord := (jPath (runFrame w 7)).append mirrorWord

def iRoom (s : Room) : Room := mirror (jRoom (mirror^[7] s))

def offer (w : LocalWord) : LocalWord := w.append (readCell (.inr (Timed150.j 0 3)))

def opens (a : Pair) : Prop := eight a.1 3 = true

end Seeker.Axes277
