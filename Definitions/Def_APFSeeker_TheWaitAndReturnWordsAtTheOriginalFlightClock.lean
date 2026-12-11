/-
APF Foundation Ledger — reconstruction for Sib 325 item 3.
name: APFSeeker_TheWaitAndReturnWordsAtTheOriginalFlightClock
title: The original waiting, writing and replay words, and the depth read from a continuation profile
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original grid and whole-word commitment, Paper 1 Supplement v9.28, original flight trials 101 and 102 and Sib 325.
status: Original reached serving domain in the supplied world.
statement: Both clock types and the original words are retained. The profile lookup uses the mathematical reading of the complete profile.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheClockCutsAndExtremeSupportOfTheOriginalFlight

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField onlyAtJ gainPair zeroJ)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (state field joint num)
open APFMark.Inside (twoModulators)
open Seeker.Dispatch (Room keys)
open Seeker.Lineage091 (flightWord91 move91)
open Seeker.Lineage092 (served92)
open Seeker.Service097 (LocalWord)
open Seeker.Return (satisfies cls)
open Seeker.Price086 (bill86)
open Seeker.Derivation (sameWord)

namespace Seeker.Orbit101

/-- Common gain on both opposed components of the same original home field. -/
def homeGain (n : ℕ) (g : ℤ × ℤ) : Prop := ∀ j : TwoWays.Joint2,
  gainPair false (((fly^[n]) (onlyAtJ site site (gainPair false j))) site site) = joint g (gainPair false j)

/-- The actual home writer is placed between the waiting flights and the replay. -/
def backWord101 (wait replay : ℕ) : LocalWord :=
  ((laps101 wait).append (Word.single (writer site))).append (laps101 replay)

end Seeker.Orbit101

open Seeker.Orbit101

namespace Seeker.Bill101

def restored101 (n wait : ℕ) : LocalWord := (outward101 (n+1)).append (backWord101 wait n)

end Seeker.Bill101

open Seeker.Bill101

namespace Seeker.TickOrbit101

def repair (o : Offset) (n wait : ℕ) : Word Fr (clock (next o)) (clock o) :=
  (tail o).append ((backWord101 wait n).append (pre o))

def loop (o : Offset) (n wait : ℕ) : Word Fr gTwo (clock o) :=
  (restored101 n wait).append (pre o)

end Seeker.TickOrbit101

open Seeker.TickOrbit101

namespace Seeker.AllDepth101

/-- First member of the certified power-of-five sequence at or above the requested depth. -/
def checkpoint101 : ℕ → ℕ
  | 0 => 2
  | n+1 => let z := checkpoint101 n
           if n+1 ≤ z then z else 5*z

def wait101 (n : ℕ) := checkpoint101 (n+1) - (n+1)

end Seeker.AllDepth101

open Seeker.AllDepth101

namespace Seeker.Unlabelled102

/-- Only the clock and original continuation reading are data here.
Reachable successful finishes of the unchanged process supply the domain. -/
def occurs102 (C : NNReal) (hr : Respects C) (o : Offset) (P : WordFrom Fr (clock o) → Prop)
    (n : ℕ) : Prop :=
  ∃ base y : Room, y ∈ served92 C hr base ∧ InClass C (clock o) (placed o (room101 n y)) = P

/-- Semantic lookup on the reached B01 domain. Zero is an unused default off that domain. -/
noncomputable def depthOf102 (C : NNReal) (hr : Respects C) (o : Offset)
    (P : WordFrom Fr (clock o) → Prop) : ℕ := by
  classical
  exact if h : ∃ n, occurs102 C hr o P n then Classical.choose h else 0

def afterLap102 (o : Offset) (n : ℕ) : ℕ := match o with
  | .first | .second => n
  | .third => n+1

private def before (o : Offset) (n : ℕ) : ℕ := match o with
  | .first | .second => n
  | .third => n-1

/-- One word-valued function of the current profile at the specified clock.
    Evaluating it is a mathematical operation on the complete reading. -/
noncomputable def pick102 (C : NNReal) (hr : Respects C) (o : Offset)
    (P : WordFrom Fr (clock (next o)) → Prop) : Word Fr (clock (next o)) (clock o) :=
  let n := before o (depthOf102 C hr (next o) P)
  repair o n (wait101 n)

end Seeker.Unlabelled102
