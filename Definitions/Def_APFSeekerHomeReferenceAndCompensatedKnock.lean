/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeekerHomeReferenceAndCompensatedKnock
title: The initial companion signs and one compensated native knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: The initial companion signs and one compensated native knock. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_comparison_is_mark_sensitive_and_no_common_grid_extraction_matches_it
import Theorems.Thm_APFSeeker_the_two_questions_determine_the_unique_gaussian_reference_from_the_receiver_test

set_option autoImplicit false

namespace Seeker.Home293

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292

/-- The two bits at the entry to the original writer. -/
def raw (m : Contact.Memory) : Prop := value (m.2 9) = true ∧ value (m.2 12) = true

def occupied (m : Contact.Memory) : Prop :=
  ∀ i, APFMark.Inside.sideAt twoModulators.dims twoModulators.content i m = true

/-- Undo the forthcoming drive flip exactly when the signs are both blank.
    The two outside places occupy expression indices zero and one. -/
def compensate : Wire twoModulators.dims :=
  (fun i => .var i.val, fun j =>
    if j.val = 9 then diffE (.var 11) (.cross (.beside (.var 15) (.var 19)))
    else .var (2+j.val))

def preword : LocalWord := .single (.marks (0,0) (.wire twoModulators compensate))
def prestate (s : Room) : Room := (s.1,runWire twoModulators.dims compensate s.2)
def block (w : LocalWord) := (w.append preword).append (nativeWord 1)
def result (s : Room) := after 1 (prestate s)

def again (w : LocalWord) : ℕ → LocalWord
  | 0 => w
  | n+1 => block (again w n)
def reached (s : Room) : ℕ → Room
  | 0 => s
  | n+1 => result (reached s n)

def advance (j : Fin 4) := if j = 3 then j else j + 1

def inspect (w : LocalWord) : LocalWord := w.append (readCell (.inr (Timed150.j 1 5)))

def fits (C : NNReal) (b : Bool) (w : LocalWord) : Prop :=
  ∀ n : ℕ, n < 4 → (ready C b (runBoth (walk w n)) ↔ allowed C b (walk w n))

def chooseStep (f : Bool → Bool → Bool) (j : Fin 4) : Fin 4 :=
  if f (eight j 3) (eight j 7) then j + 1 else j

end Seeker.Home293
