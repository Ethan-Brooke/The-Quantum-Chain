/-
name: APFVoid_SevenOriginalTrialsTheirBillsAndACodeForTheirFourReads
title: Seven original trials, their bills, and a code for their four reads
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 Trial, trial, ending, bill, addresses: the seven, their words, ends, bills and records. writeWay, readWay: a mark and its reading. code, slot, decoded, reconstruct, lookup, represents: a label for each trial, and how many labels are
 enough. marginal, linkage: a size in proportion to the allowance.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.Def_APFVoid_MakingsAtTheOccupiedPlaceTheTwoOpposedOutcomesAndAFourthRecord
import Theorems.Thm_APFVoid_makings_at_the_occupied_place_that_keep_both_opposed_outcomes_open_reuse_the_three_records_and_a_fourth_record_can_be_kept_with_the_whole_task_at_four_units

set_option autoImplicit false

namespace Astra.HorizonAllocation097

open APFOne APFOne.OccupiedFlight APFPaper1.Continuation APFPaper6

open APFOne.TicksBeforePair (site)

open APFOne.FirstPairRecord (start)

open Seeker.Contact (Memory)

open Seeker.RingTest (D)

open Seeker.Five097 (packed97)

open Seeker.Chain097 (history97)

open Seeker.Derivation (flatFinish)

open Astra.CapacityReadback097 (Room)

open Astra.SaturationSource097 (make fourth wayKey oldKeys)

open Astra.SaturatedHistories (LocalWord)

inductive Trial
  | kept
  | single (way side : Bool)
  | double (firstSide : Bool)
  deriving DecidableEq

abbrev writeWay (w s : Bool) : Fr gTwo gTwo := make (.inl (w,s))

abbrev readWay (w s : Bool) : Fr gTwo gTwo := .grid _ (.rd (0,0) w site s)

def ending (m : Memory) : Trial → Room
  | .kept => flatFinish m
  | .single w s => fourth w s m
  | .double s => act (writeWay false (!s)) (fourth true s m)

def trial (x y : D) : Trial → LocalWord
  | .kept => history97 x y
  | .single w s => SaturationSource097.extended x y w s
  | .double s => (SaturationSource097.extended x y true s).append (.single (writeWay false (!s)))

abbrev bill : Trial → ℕ
  | .kept => 3
  | .single .. => 4
  | .double _ => 5

/-- Mask of the four way-address answers in one 102-option alphabet.
    Bits 0,1 are second-way false/true; bits 2,3 are first-way false/true. -/
def code : Trial → Fin 102
  | .kept => 0
  | .single false false => 1
  | .single false true => 2
  | .single true false => 4
  | .single true true => 8
  | .double false => 6
  | .double true => 9

def slot (w s : Bool) : ℕ := 2 * w.toNat + s.toNat

def decoded (v : Fin 102) (w s : Bool) := v.val.testBit (slot w s)

def reconstruct (v : Fin 102) : ℕ :=
  (decoded v false false).toNat + 2 * (decoded v false true).toNat +
    4 * (decoded v true false).toNat + 8 * (decoded v true true).toNat

def lookup (n : ℕ) : Trial :=
  match n with
  | 1 => .single false false
  | 2 => .single false true
  | 4 => .single true false
  | 8 => .single true true
  | 6 => .double false
  | 9 => .double true
  | _ => .kept

/-- Lossless storage of exactly the four native read answers on the seven
    displayed endings, with unrestricted encoders and decoders. -/
def represents (m : Memory) (k : Fin 62) :=
  ∃ put : Trial → (Fin k.val → Fin 102),
  ∃ get : (Fin k.val → Fin 102) → Bool → Bool → Bool,
  ∀ t w s, runs (readWay w s) (ending m t) ↔ get (put t) w s = true

def addresses : Trial → Finset (Rec gTwo)
  | .kept => oldKeys
  | .single w s => insert (wayKey w s) oldKeys
  | .double s => insert (wayKey false (!s)) (insert (wayKey true s) oldKeys)

/-- A proposed proportional calibration, in nats per one ε of record cost.
    For this implication the complete chosen marginal is available to 097. -/
noncomputable def marginal (k : Fin 62) : ℝ := k.val * Real.log 102

def linkage (G : NNReal) (k : Fin 62) (h : ℝ) :=
  h * (cap G gTwo : ℝ) = marginal k

end Astra.HorizonAllocation097
