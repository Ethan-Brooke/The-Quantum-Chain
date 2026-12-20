/-
APF Foundation Ledger — private research, Seeker 227
name: APFSeeker_the_first_make_and_the_two_linked_flights_reach_the_original_writer
title: Both launches use the home pair key and the reached tube state feeds the unaltered original writer and keeper
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 target 1, Tube038 and the original sameWord.
statement: Both launches use the home pair key and the reached tube state feeds the unaltered original writer and keeper. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_six_tick_tube_returns_restore_the_singlet_before_the_last_pair_projection

set_option autoImplicit false

namespace Seeker.Return227

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start rawJoint target)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer writeServe pairKey)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Price086 (bill86)
open Seeker.Coupling (trial motion cutQ twiceQ)
open Seeker.Derivation (sameWord)
open Seeker.Tube038 (seat T)
open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ tiedAt)
open APFPaper6.TwoWays (Joint2 singlet)
open APFSib.Links (tickFirstThrough tickSecondThrough)

theorem early (b : Bool) (m : Memory) :
    stepQO gTwo gTwo (writer site) (initial b m) (seat T (target site m)) := by
  have first : gainPair false (onlyAtJ site site (rawJoint b) site site) = singlet := by
    cases b <;> rfl
  constructor
  · change gainPair false (onlyAtJ site site (rawJoint b) site site) ≠ zeroJ
    rw [first]
    decide
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) rfl) rfl
  · change (fun r => decide (r = pairKey site)) =
      Function.update (fun _ => false) (pairKey site) true
    funext r
    by_cases e : r = pairKey site
    · subst r; simp
    · simp [e]
  · change onlyAtJ site site singlet =
      onlyAtJ site site (gainPair false (onlyAtJ site site (rawJoint b) site site))
    rw [first]

theorem firstLeg (s : Room) : Executes stepQO firstThree (seat T s)
    (seat T (Dispatch.shiftGrid s (lap s.1.2))) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem runFirst (b : Bool) (m : Memory) :
    Executes stepQO prepare (initial b m) (seat T (loaded m)) :=
  ⟨_,early b m,(executes_append stepQO firstThree firstThree _ _).mpr
    ⟨_,firstLeg (target site m),firstLeg _⟩⟩

theorem runSecond (m : Memory) :
    Executes stepQO motion (seat T (loaded m)) (seat T (before m)) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
     _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem lastMake (m : Memory) :
    step gTwo gTwo (writer site) (before m) (written m) := by
  constructor
  · change gainPair false (twiceQ T firstField site site) ≠ zeroJ
    rw [atHome,live.2.2]
    exact live.2.1
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · change (target site m).1.1 = Function.update (target site m).1.1 (pairKey site) true
    funext r
    by_cases e : r = pairKey site
    · subst r; rw [Function.update_self]; change decide (pairKey site = pairKey site) = true; simp
    · exact (Function.update_of_ne e ..).symm
  · change CornerScalar.field gain (onlyAtJ site site singlet) =
      onlyAtJ site site (gainPair false (twiceQ T firstField site site))
    rw [atHome,live.2.2,← CornerScalar.localized]
    rfl

theorem runServer (m : Memory) : Executes stepQO (writeServe site)
    (seat T (before m)) (seat T (finish m)) := by
  have paid : (written m).1.1 (pairKey site) = true := by
    change decide (pairKey site = pairKey site) = true
    exact decide_eq_true rfl
  obtain ⟨ok,eq⟩ := lastMake m
  exact ⟨_,⟨ok,congrArg (seat T) eq⟩,_,⟨paid,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem original (m : Memory) : Executes stepQO sameWord.val.2
    (seat T (loaded m)) (seat T (finish m)) :=
  (executes_append stepQO motion (writeServe site) _ _).mpr ⟨_,runSecond m,runServer m⟩

theorem run (b : Bool) (m : Memory) : Executes stepQO whole
    (initial b m) (seat T (finish m)) :=
  (executes_append stepQO prepare sameWord.val.2 _ _).mpr ⟨_,runFirst b m,original m⟩

end Seeker.Return227
