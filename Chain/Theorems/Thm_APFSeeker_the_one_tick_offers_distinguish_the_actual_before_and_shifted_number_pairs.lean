/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_the_one_tick_offers_distinguish_the_actual_before_and_shifted_number_pairs
title: Exactly one required number pair opens both separate next-way offers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: Exactly one required number pair opens both separate next-way offers. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_shifted_two_knock_window_runs_on_the_original_trial_and_keeps_the_same_grid
import Theorems.Thm_APFSeeker_the_one_tick_offers_test_the_relative_number_with_a_single_address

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

theorem brightAt (u : Joint2) :
    splitLight (onlyAtJ site site u) ↔
    (u.1.r - u.2.x ≠ 0 ∨ u.1.x + u.2.r ≠ 0 ∨ u.1.y - u.2.z ≠ 0 ∨ u.1.z + u.2.y ≠ 0) ∧
    (u.1.r + u.2.x ≠ 0 ∨ u.1.x - u.2.r ≠ 0 ∨ u.1.y + u.2.z ≠ 0 ∨ u.1.z - u.2.y ≠ 0) := by
  rw [splitLight,atColumn,atColumn]
  simp [TwoWays.firstOpen,tickFirst,tickField,swapJ,point,site,ahead,behind,onlyAtJ,relay,Num4.ext_iff]
  tauto

theorem distinct (m : Memory) (h : ∀ j, held (context89 m j)) :
    ¬ (splitLight (onlyAtJ site site (demand m)) ↔
      splitLight (onlyAtJ site site (demand (afterMem 0 m)))) := by
  rw [brightAt,brightAt,demandFormula m h,demandFormula _ (Knock132.heldAfter 0 m h),
    actualTurn 0 m (h 0),unselected 0 1 m (by decide)]
  generalize readD (context89 m 0) = x
  generalize readD (context89 m 1) = y
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [headings,pairOf,TwoWays.cmul,signZ,rev,J]

theorem splitAt (C : NNReal) (hc : 1 ≤ C) {x y : Room}
    (eq : Return.cls C x = Return.cls C y) : splitLight x.1.2 ↔ splitLight y.1.2 := by
  have go (b : Bool) := (ask C hc x b).symm.trans ((sameAt C eq (test b)).trans (ask C hc y b))
  exact and_congr (go true) (go false)

end Seeker.Loader244
