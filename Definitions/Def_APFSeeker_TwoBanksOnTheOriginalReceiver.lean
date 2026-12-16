/-
APF Foundation Ledger — private research, Seeker 196
name: APFSeeker_TwoBanksOnTheOriginalReceiver
title: Two disjoint banks on the original eighteen interior cells
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, native Trial150, Sib 495 Part 10 and record 155. Supplied original receiver.
status: Definition for private research on the stated readings.
statement: One native knock, a parallel copy, and a reversible switch. The second number is read from four further cells at the same endpoint.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No independent receiver creation.
-/
import Theorems.Thm_APFSeeker_the_original_trial_supports_the_frame_and_both_endpoint_readings

set_option autoImplicit false

namespace Seeker.Relay196

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators numOfTwo signZ firstOf secondOf readsCell Wire)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served)

/-- Indices begin at zero in the interior. The two listed marks are outside this range. -/
abbrev Line := Fin 18

/-- After knocking ring two, route its two output forms to 3 and 7.
The opposite forms at 12 and 16 stay put. Copy the first outputs to 13 and 17. -/
def tap (j : Line) : Line :=
  if j = 3 then 13 else if j = 7 then 17 else
  if j = 13 then 4 else if j = 17 then 8 else j

/-- Each sign port exchanges its contents with the neighboring stored output. -/
def flip (j : Line) : Line :=
  if j = 3 then 4 else if j = 4 then 3 else
  if j = 7 then 8 else if j = 8 then 7 else
  if j = 12 then 13 else if j = 13 then 12 else
  if j = 16 then 17 else if j = 17 then 16 else j

def route (f : Line → Line) : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j => .var (2 + (f j).val))

def send (f : Line → Line) : LocalWord :=
  .single (.marks (0,0) (.wire twoModulators (route f)))

def moved (f : Line → Line) (s : Room) : Room :=
  (s.1,s.2.1,fun j => s.2.2 (f j))

def bank (s : Room) : Room := moved tap (after 1 s)

def storeWord : LocalWord := (nativeWord 1).append (send tap)

def present : LocalWord := (storeWord.append (send flip)).append (send flip)

def coord (s : Room) (j : Line) : ℤ := signZ (value (s.2.2 j))

/-- Both numbers are taken directly from one unchanged physical memory. -/
def backSigns (s : Room) : Num4 := ⟨coord s 3,coord s 7,coord s 12,coord s 16⟩

def members (s : Room) : List Num4 := [reading s,backSigns s]

/-- Four selected gates on each ring. The same expected patterns govern the whole scan. -/
def pins : List (Fin 8) := [2,3,6,7]

abbrev Pattern := Fin 2 → Fin 8 → Bool

def matchAt (s : Room) (p : Pattern) : Prop :=
  ∀ k : Fin 2, ∀ i ∈ pins, value (s.2.2 (Timed150.j k i)) = p k i

def verify (p : Pattern) (m : Form) : LocalWord :=
  (Trace150.scan 0 (p 0) m pins).append (Trace150.scan 1 (p 1) m pins)

def signals (s : Room) : Pattern := fun k i => value (s.2.2 (Timed150.j k i))

def tested (p : Pattern) (m : Form) : LocalWord := present.append (verify p m)

end Seeker.Relay196
