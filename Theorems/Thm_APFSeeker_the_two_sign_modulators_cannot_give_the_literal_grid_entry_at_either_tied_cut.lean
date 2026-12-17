/-
APF Foundation Ledger — private research, Seeker 227
name: APFSeeker_the_two_sign_modulators_cannot_give_the_literal_grid_entry_at_either_tied_cut
title: At both actual makes even arbitrary replacement rings cannot give the struck grid number by the existing literal reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 target 1, Tube038 and the original sameWord.
statement: At both actual makes even arbitrary replacement rings cannot give the struck grid number by the existing literal reading. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_serving_word_returns_both_product_starts_to_the_same_tube_singlet

set_option autoImplicit false

namespace Seeker.Return227

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start rawJoint target)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer writeServe)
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

open APFMark.Inside (numOfTwo firstOf secondOf signZ)

theorem nonzeroFirst (m : Memory) :
    (numOfTwo (firstOf m) (secondOf m)).r ≠ 0 := by
  change signZ _ ≠ 0
  unfold signZ
  split <;> decide

theorem misses (m : Memory) (j : Joint2) (h : j.1.r = 0) :
    j.1 ≠ numOfTwo (firstOf m) (secondOf m) := by
  intro e
  exact nonzeroFirst m ((congrArg Num4.r e).symm.trans h)

theorem noLiteralSinglet (m : Memory) (a : ℤ × ℤ) :
    (CornerScalar.joint a singlet).1 ≠ numOfTwo (firstOf m) (secondOf m) := by
  apply misses m
  simp [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,singlet]

theorem noReading (m u : Memory) :
    ((target site m).1.2 site site).1 ≠ numOfTwo (firstOf u) (secondOf u) ∧
    ((before m).1.2 site site).1 ≠ numOfTwo (firstOf u) (secondOf u) ∧
    ((written m).1.2 site site).1 ≠ numOfTwo (firstOf u) (secondOf u) ∧
    ((finish m).1.2 site site).1 ≠ numOfTwo (firstOf u) (secondOf u) := by
  have old : (target site m).1.2 site site = singlet := by
    change onlyAtJ site site singlet site site = singlet
    simp [onlyAtJ]
  have home : (before m).1.2 site site = recovered := atHome
  have last : (written m).1.2 site site = recovered := by
    change CornerScalar.joint gain ((target site m).1.2 site site) = recovered
    rw [old]
    rfl
  have z : recovered.1.r = 0 := by decide
  have exit := misses u ((written m).1.2 site site) (by rw [last]; exact z)
  exact ⟨misses u _ (by rw [old]; rfl),misses u _ (by rw [home]; exact z),exit,exit⟩

theorem failsAgree (m : Memory) :
    ¬ Agree (0,0) site site (target site m) ∧
    ¬ Agree (0,0) site site (before m) ∧
    ¬ Agree (0,0) site site (written m) ∧
    ¬ Agree (0,0) site site (finish m) :=
  ⟨(noReading m m).1,(noReading m m).2.1,(noReading m m).2.2.1,
    (noReading m (finish m).2).2.2.2⟩

end Seeker.Return227
