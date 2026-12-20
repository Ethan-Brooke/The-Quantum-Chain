/-
APF Foundation Ledger — private research, Seeker 315
name: APFSeeker_the_fixed_followup_stage_has_exactly_the_guard_of_the_original_offer
title: The staged native word executes exactly on the old guard and reaches the specified relative orientation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and Seeker 314 and master 76103a2.
statement: The staged native word executes exactly on the old guard and reaches the specified relative orientation. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_copy_and_any_number_of_knocks_leave_the_original_task_live_at_the_same_three_keys
import Theorems.Thm_APFSeeker_an_aligned_pair_gives_all_the_same_successor_effects_as_its_reference

set_option autoImplicit false

namespace Seeker.Serial315
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder

open Seeker.Prediction312 APFSib.TheFarEndAtTheEnds
open APFMark.Inside (signZ drawCell)

open Seeker.Odds313

open Seeker.Refine314

variable {C : NNReal} {hr : Respects C} {x s y z : Room} {w v : Offer}

theorem stagePaid (hc : 1 ≤ C) (p : paid C hr x w s) (r : Room) (n : ℕ)
    (go : 0 < chance s (screen r)) :
    paid C hr x (w.append (stageWord r n)) (landed r n s) ∧
    alignedAt n (landed r n s) := by
  rw [stageWord,← Word.append_assoc]
  exact setting (success hc p r ((native hc p r).mpr go)).1 n

theorem stageIff (hc : 1 ≤ C) (p : paid C hr x w s) (r : Room) (n : ℕ) :
    remaining C x w ⟨gTwo,stageWord r n⟩ ↔ 0 < chance s (screen r) := by
  constructor
  · intro h
    obtain ⟨t,run⟩ := (p.2.2.2.2.2 (stageWord r n)).mp h |>.1
    obtain ⟨z,a,_⟩ := (executes_append step (ask r) (turns n) s t).mp run
    exact (native hc p r).mp ((paidTest hc p _).2.2.1.mpr ((executes s _).mp ⟨z,a⟩))
  · intro h
    exact (stagePaid hc p r n h).1.2.1

theorem target {r : Room} (q : paid C hr y v r) :
    ray (received (opposite r)) = screen r := by
  have t := oppositeEffect q
  unfold screen at t
  rw [sub_sub_cancel] at t
  unfold screen
  rw [← t,sub_sub_cancel]

theorem conditionalRead {r : Room} {n : ℕ} (hc : 1 ≤ C) (p : paid C hr x w s)
    (ref : alignedAt n r) (e : screen z = ray (received r))
    (go : 0 < chance s (screen z)) {A : Mx 2} (a : valid A) :
    chance (landed z n s) A = chance r A ∧
    screen z * A * screen z = chance (landed z n s) A • screen z ∧
    chance s (screen z * A * screen z) = chance s (screen z) * chance (landed z n s) A := by
  obtain ⟨u,j⟩ := stagePaid hc p z n go
  have b := alignedRead hc u j ref a
  have f : state (received r).1 A = chance (landed z n s) A := (halved r A).trans b.symm
  have c := compression (received r) a.1
  rw [← e,f] at c
  refine ⟨b,c,?_⟩
  rw [c,← halved,map_smul,halved,smul_eq_mul,mul_comm]

end Seeker.Serial315
