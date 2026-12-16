/-
APF Foundation Ledger — private research, Seeker 191
name: APFSeeker_TheReleaseOfASustainedInputOnTheServedRing
title: Releasing one sustained input on the served ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Trace150 cut and Erase151 bare implement a single change followed by uninterrupted native ticks. The positive test is the original returning tap.
statement: Hold for t updates, withdraw once, then leave the drive low. Optional serial tests each use the same gate.
-/
import Definitions.Def_APFSeeker_InterruptionsOfTheKnockOnTheFirstRing

set_option autoImplicit false

namespace Seeker.Withdraw191

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)

open APFSib.EightMarks (Net HalfTurn inputAt e4Net valueOf)

open Seeker.Origin188 (probeAt prefixAt result commands inspect)
open Seeker.Source190 (predict ordinary drawing possible Row)


def releaseAt (w : LocalWord) (t : ℕ) : LocalWord :=
  (w.append (Erase151.bare 0 t)).append (.single (feedback 0))

def off (s : Room) (t : ℕ) : Room := cut 0 (cut 0 s t) 0

def waitLow (k : ℕ) : List (Fin 3) := List.replicate k 0

def observe (w : LocalWord) : ℕ → LocalWord
  | 0 => w.append inspect
  | i+1 => ((observe w i).append (commands [0])).append inspect

def joined (C : NNReal) (hr : Respects C) (b : Bool)
    (w v : LocalWord) (s t : Room) : Prop :=
  Complete C hr b w s ∧ Complete C hr b v t ∧ cls C s = cls C t ∧
    residual C s = residual C t ∧
    ∀ q : WordFrom Fr gTwo, InClass C gTwo (launch b) ⟨q.1,w.append q.2⟩ ↔
      InClass C gTwo (launch b) ⟨q.1,v.append q.2⟩

end Seeker.Withdraw191
