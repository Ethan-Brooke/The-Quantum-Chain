/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_changing_one_initial_ring_changes_the_required_ratio_even_when_both_products_are_live
title: Both admissible number pairs are live but the extra initial knock changes the required relative heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: Both admissible number pairs are live but the extra initial knock changes the required relative heading. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoWindowsAndTheSingleWayProbes

set_option autoImplicit false

namespace Seeker.Loader244

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)

open Seeker.Knock132 (afterMem)

theorem demandFormula (m : Memory) (h : ∀ j, held (context89 m j)) :
    let x := readD (context89 m 0)
    let y := readD (context89 m 1)
    demand m = pairOf (headings x y) (headings (rev x) y) := by
  dsimp only [demand]
  rw [readNative,readNative,twiceSelected 0 m h,unselected 0 1 (afterMem 0 m) (by decide),
    unselected 0 1 m (by decide)]

theorem allLive (m : Memory) (h : ∀ j, held (context89 m j)) : light (demand m) := by
  rw [demandFormula m h]
  generalize readD (context89 m 0) = x
  generalize readD (context89 m 1) = y
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [light,bothColumns,SideOpen,headings,pairOf,TwoWays.cmul,signZ,rev]

theorem changed (m : Memory) (h : ∀ j, held (context89 m j)) :
    ¬ relative (demand m).1 (demand (afterMem 0 m)).1 := by
  rw [demandFormula m h,demandFormula _ (Knock132.heldAfter 0 m h),actualTurn 0 m (h 0),
    unselected 0 1 m (by decide)]
  generalize readD (context89 m 0) = x
  generalize readD (context89 m 1) = y
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [relative,headings,pairOf,TwoWays.cmul,signZ,rev,J]

end Seeker.Loader244
