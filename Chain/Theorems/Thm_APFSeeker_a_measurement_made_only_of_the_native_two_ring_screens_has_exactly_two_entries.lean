/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_a_measurement_made_only_of_the_native_two_ring_screens_has_exactly_two_entries
title: The direct native screens alone cannot supply a normalized three entry list
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: The direct native screens alone cannot supply a normalized three entry list. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_alternative_rates_are_normalized_on_every_single_measurement_even_beyond_three

set_option autoImplicit false

namespace Seeker.Certain316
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

open Seeker.Serial315

theorem diagonal (z : Room) : screen z 0 0 = 1/2 := by
  change (1 : Mx 2) 0 0 - unitPair z 0 * star (unitPair z 0) = _
  rw [one_apply_eq,diagonalValue]
  norm_num

theorem exactlyTwo (m : OccMs 2) (h : ∀ i, ∃ z : Room, (m.2.1 i).1 = screen z) :
    m.1 = 2 := by
  have eq : ∀ i, (m.2.1 i).1 0 0 = 1/2 := by
    intro i
    obtain ⟨z,e⟩ := h i
    exact (congrArg (fun A : Mx 2 => A 0 0) e).trans (diagonal z)
  have f := congrArg (fun A : Mx 2 => A 0 0) m.2.2
  change (∑ i, (m.2.1 i).1) 0 0 = (1 : Mx 2) 0 0 at f
  rw [Matrix.sum_apply,one_apply_eq] at f
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at f
  have t : (m.1 : ℂ) = 2 := by
    calc
      _ = (m.1 : ℂ) * (1/2) * 2 := by ring
      _ = 2 := by rw [f,one_mul]
  exact_mod_cast t

theorem onScreens (y s : Room) (m : OccMs 2)
    (h : ∀ i, ∃ z : Room, (m.2.1 i).1 = screen z) :
    ∑ i, listed y s 2 (m.2.1 i).1 = 1 := by
  have b := (ratesFor y s m).2
  exact (congrArg (fun k => ∑ i, listed y s k (m.2.1 i).1) (exactlyTwo m h)).symm.trans b

end Seeker.Certain316
