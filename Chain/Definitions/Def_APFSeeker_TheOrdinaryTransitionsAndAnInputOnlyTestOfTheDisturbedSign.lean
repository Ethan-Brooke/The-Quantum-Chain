/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_TheOrdinaryTransitionsAndAnInputOnlyTestOfTheDisturbedSign
title: Ordinary transitions on eight named marks and an input-only response test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib network grammar, original 189 calibration, and four ordinary E4 traces.
statement: Each row is an arbitrary set of sources. Observed agreement is restricted to ordinary motion. The candidates are finite lists whose coverage requires proof.
-/
import Theorems.Thm_APFSeeker_the_original_held_start_has_both_responses_at_three_keys

set_option autoImplicit false

namespace Seeker.Source190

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


abbrev Row := Finset (Option (Fin 8))

/-- The observed ordinary data consist of four starts and the steps of all four
    successive knocks. This definition asks only for readings on those inputs. -/
def ordinary (w : Net 8) : Prop :=
  ∀ c : Fin 4, APFSib.EightMarks.step w (inputAt c) (eight c) = eight c ∧
    ∀ t : Fin 4, APFSib.EightMarks.run w (inputAt (c+1)) (eight c) (t.val+1) =
      APFSib.EightMarks.run e4Net (inputAt (c+1)) (eight c) (t.val+1)

/-- Each pair encodes the pre-update vector including its input at bit 8,
    and the observed next gate vector. -/
def samples : List (ℕ × ℕ) :=
  [(73,73),
   (329,72),
   (328,74),
   (330,10),
   (266,138),
   (394,138),
   (138,154),
   (154,146),
   (146,150),
   (150,148),
   (148,148),
   (404,132),
   (388,164),
   (420,36),
   (292,100),
   (356,100),
   (100,101),
   (101,97),
   (97,105),
   (105,73)]

def matchesRow (r : Row) (i : Fin 8) (x y : ℕ) : Prop :=
  (decide (∀ s ∈ r, x.testBit (match s with | none => 8 | some k => k.val) = false)) =
    y.testBit i.val

def hull : Fin 8 → Row :=
  ![{none, some 1, some 4, some 7}, {some 0, some 2, some 5}, {some 0, some 3}, {some 2, some 4}, {none, some 0, some 5, some 6}, {some 1, some 3, some 4}, {some 1, some 4, some 7}, {some 0, some 5, some 6}]

def possible : Fin 8 → List Row :=
  ![[{none, some 1, some 4}, {none, some 7}, {none, some 1, some 7}, {none, some 4, some 7}, {none, some 1, some 4, some 7}],
    [{some 0, some 2}, {some 0, some 2, some 5}],
    [{some 0, some 3}],
    [{some 2, some 4}],
    [{none, some 0, some 5}, {none, some 6}, {none, some 0, some 6}, {none, some 5, some 6}, {none, some 0, some 5, some 6}],
    [{some 3, some 4}, {some 1, some 3, some 4}],
    [{some 1, some 7}, {some 1, some 4, some 7}],
    [{some 5, some 6}, {some 0, some 5, some 6}]]

def opposite : Equiv.Perm (Fin 8) :=
  ⟨![4,5,3,2,0,1,7,6], ![4,5,3,2,0,1,7,6], by decide, by decide⟩

def mirror (r : Row) : Row :=
  r.map (Equiv.optionCongr opposite).toEmbedding

def drawing (a b d : Row) : Net 8 :=
  ![a,b,{some 0, some 3},{some 2, some 4},mirror a,mirror b,d,mirror d]

def command (w : Net 8) (c : Fin 3) (x : Gates) : Gates :=
  if c = 2 then op 2 x else APFSib.EightMarks.step w (decide (c = 1)) x

def predict (w : Net 8) (u : List (Fin 3)) : Gates :=
  u.foldl (fun x c => command w c x) (eight 0)

def returnTest : List (Fin 3) := [1,1,1,0,1,0,0,1,0,0,0,0,0]

end Seeker.Source190
