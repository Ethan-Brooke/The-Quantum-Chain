/-
name: APFVoid_TheLapsAfterTheServiceOf096TheirFieldsTheTerminalWordAndTheTwoSelections
title: The laps after the service of 096, their fields, the terminal word, and the two selections
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/multiplicity_096 and opposite_deletion, 22 December 2026, on his yes of 09:46 to MSG builder 615; research,
 carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 1. Row, front, seed, field, point, ways, imbalance: rows of the field, the amplitude read, the field lap by lap, and the counts of paths.
 2. source, kept, state, run, serviceRun: the start, what the service leaves, and the words of the laps.
 3. selectRow, probe, terminalWord, test: the terminal word. armState, armRun, screenedLap, readAfterCut, bothCuts: the two selections.
 4. selectedRoom, returnSite, flying, remade, flyingWord, remadeWord: the two histories that become one.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends
import Mathlib.Data.Complex.Basic

set_option autoImplicit false

namespace Astra.EmissionMultiplicity
noncomputable section

open APFPaper6 APFPaper6.TurnRule3

open APFPaper6.MarkGrid (tickField)

open APFPaper6.TwoWaysGrid (zeroJ onlyAtJ)

open APFOne

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (lapRuns91 move91 flightWord91)

open Seeker.Derivation (flatFinish)

open APFPaper1.Continuation

open APFOne.OccupiedFlight (charge charge_append)

abbrev Row := V3 → Num4

def nil4 : Num4 := ⟨0,0,0,0⟩

def pt (x y z : ℤ) : V3 := ⟨x,y,z⟩

/-- Complex amplitude on the positive second-way heading of this row. -/
def front (v : Num4) : ℂ := ⟨v.r,v.x⟩

def back (v : Num4) : ℂ := ⟨v.y,v.z⟩

def lap (f : Row) : Row := tickField 0 (tickField 2 (tickField 1 f))

def bound (f : Row) (a b : ℤ) : Prop :=
  ∀ x y z, a < x ∨ b < z → f (pt x y z) = nil4

/-- The upper row of the actual kept joint at home immediately after the first service. -/
def seed : Row := fun q => if q = site then ⟨0,0,0,-4⟩ else nil4

def field : ℕ → Row
  | 0 => seed
  | n+1 => lap (field n)

def point (n : ℕ) (k : ℤ) : V3 := pt n ((n:ℤ)-2*k) n

/-- Number of choices of k backward y steps in n laps, extended by zero to negative k. -/
def ways : ℕ → ℤ → ℕ
  | 0,k => if k=0 then 1 else 0
  | n+1,k => ways n k + ways n (k-1)

/-- Competing paths according to the direction of their first y step. -/
def imbalance (n : ℕ) (k : ℤ) : ℤ := (ways n k : ℤ) - ways n (k-1)

abbrev W := Word Fr gTwo gTwo

def source := FirstPairRecord.start site false Seeker.Pair083.named83

def kept := flatFinish Seeker.Pair083.named83

def state : ℕ → Room
  | 0 => kept
  | n+1 => move91 (state n)

def run : ℕ → W
  | 0 => Word.nil _
  | n+1 => (run n).append flightWord91

def serviceRun (n : ℕ) : W := Seeker.Coupling.trial.append (run n)

def selectRow : Fr gTwo gTwo := .grid _ (.mk (0,0) true site true)

def probe (q : V3) : Fr gTwo gTwo := .grid _ (.mk (0,0) false q true)

def terminalWord (q : V3) : W := .cons selectRow (.single (probe q))

def test (n : ℕ) (k : ℤ) : W := (serviceRun (n+1)).append (terminalWord (point (n+1) k))

def addr (w : Bool) (p : V3) : Rec gTwo :=
  inlE gTwo (TiedGrid.wayRec w (0,0) p true)

def branchIndex (minus : Bool) : ℤ := if minus then 1 else 0

def branchSign (minus : Bool) : ℤ := if minus then -1 else 1

def armState (minus : Bool) : ℕ → Room
  | 0 => act (probe (point 1 (branchIndex minus))) (state 1)
  | n+1 => move91 (armState minus n)

def armRun (minus : Bool) (n : ℕ) : W :=
  ((serviceRun 1).append (.single (probe (point 1 (branchIndex minus))))).append (run n)

def armRow (minus : Bool) (n : ℕ) (q : V3) : Num4 := ((armState minus n).1.2 site q).1

def upperRow (s : Room) (q : V3) : Num4 := ((s.1.2 site q).1)

def screenedLap (s : Room) (q : V3) := move91 (act (probe q) s)

def readAfterCut (s : Room) (n : ℕ) (k : ℤ) (lastBack : Bool) : ℂ :=
  front (upperRow (screenedLap s (point (n+1) (k-branchIndex lastBack))) (point (n+2) k))

def prepoint (n : ℕ) (k : ℤ) (b : Bool) := point (n+1) (k-branchIndex b)

/-- Both boundary selections are native makes; the same two terminal fragments
    are used on every resulting room. -/
def bothCuts (a b : Bool) (n : ℕ) (k : ℤ) : W :=
  ((armRun a n).append (.single (probe (prepoint n k b)))).append
    (flightWord91.append (terminalWord (point (n+2) k)))

def untilFinalProbe (n : ℕ) : W := (serviceRun (n+1)).append (.single selectRow)

/-- The raw result of the two native selections when they execute. -/
def selectedRoom (q : V3) (s : Room) : Room := act (probe q) (act selectRow s)

/-- Read the first forward branch once more after two additional laps. -/
def returnSite := point 1 0

def flying := armState false 2

def remade := act (probe returnSite) flying

def flyingWord := armRun false 2

def remadeWord := flyingWord.append (.single (probe returnSite))

def pulse (v : V3) : Num4 := if v = returnSite then ⟨4,0,0,0⟩ else nil4

end

end Astra.EmissionMultiplicity
