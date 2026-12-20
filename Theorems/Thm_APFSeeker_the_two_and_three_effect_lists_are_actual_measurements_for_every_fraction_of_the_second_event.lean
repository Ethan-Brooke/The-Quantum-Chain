/-
APF Foundation Ledger — private research, Seeker 314
name: APFSeeker_the_two_and_three_effect_lists_are_actual_measurements_for_every_fraction_of_the_second_event
title: Both represented lists are measurements and their common effect is unchanged under every division of the other one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 and master 76103a2.
statement: Both represented lists are measurements and their common effect is unchanged under every division of the other one. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_AnUnalteredReferenceAndTwoWaysOfContinuingItsAlternative

set_option autoImplicit false

namespace Seeker.Refine314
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

theorem lists (r : Room) {a : ℝ} (lo : 0 < a) (hi : a < 1) :
    (∃ m : OccMs 2, ∃ h : m.1 = 2, ∀ i, (m.2.1 (Fin.cast h.symm i)).1 = two r i) ∧
    (∃ m : OccMs 2, ∃ h : m.1 = 3, ∀ i, (m.2.1 (Fin.cast h.symm i)).1 = threeWay r a i) ∧
    two r 0 = threeWay r a 0 ∧ two r 1 = threeWay r a 1 + threeWay r a 2 := by
  have val : valid (screen r) := flipValid (rayData (received r)).2.2.1
  obtain ⟨p,hp⟩ := available (by decide) (flipValid val)
  obtain ⟨q,hq⟩ := actualScreen r
  obtain ⟨u,hu⟩ := available (by decide) (scaleValid val lo.le hi.le)
  obtain ⟨v,hv⟩ := available (by decide)
    (scaleValid val (sub_nonneg.mpr hi.le) (sub_le_self 1 lo.le))
  have split : a • screen r + (1-a) • screen r = screen r := by
    rw [← add_smul,add_sub_cancel,one_smul]
  have b : ∑ i, (![p,q] i).1 = 1 := by simp [Fin.sum_univ_two,hp,hq]
  have c : ∑ i, (![p,u,v] i).1 = 1 := by simp [Fin.sum_univ_succ,hp,hu,hv,split]
  refine ⟨⟨⟨2,![p,q],b⟩,rfl,?_⟩,⟨⟨3,![p,u,v],c⟩,rfl,?_⟩,rfl,split.symm⟩
  · intro i
    fin_cases i
    · exact hp
    · exact hq
  · intro i
    fin_cases i
    · exact hp
    · exact hu
    · exact hv

theorem weights (s r : Room) (a : ℝ) :
    chance s (threeWay r a 0) = 1 - chance s (screen r) ∧
    chance s (threeWay r a 1) = a * chance s (screen r) ∧
    chance s (threeWay r a 2) = (1-a) * chance s (screen r) := by
  change chance s (1-screen r) = _ ∧ chance s (a • screen r) = _ ∧
    chance s ((1-a) • screen r) = _
  simp only [← halved,map_sub,map_smul,sizeOne,smul_eq_mul,and_self]

end Seeker.Refine314
