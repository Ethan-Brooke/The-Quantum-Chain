/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_the_alternative_rates_are_normalized_on_every_single_measurement_even_beyond_three
title: List dependent readings can preserve all support and remain positive and normalized for every measurement
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: List dependent readings can preserve all support and remain positive and normalized for every measurement. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_list_dependent_change_of_binary_odds_preserves_zero_one_and_complements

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

theorem ratesFor (y s : Room) (m : OccMs 2) :
    (∀ i, 0 ≤ listed y s m.1 (m.2.1 i).1 ∧
      (0 < listed y s m.1 (m.2.1 i).1 ↔ 0 < chance y (m.2.1 i).1) ∧
      (listed y s m.1 (m.2.1 i).1 = 1 ↔ chance y (m.2.1 i).1 = 1)) ∧
    ∑ i, listed y s m.1 (m.2.1 i).1 = 1 := by
  constructor
  · intro i
    have a := compare y s m.1 (actual (m.2.1 i) rfl)
    exact ⟨a.1,a.2.1,a.2.2.1⟩
  rcases m with ⟨k,f,h⟩
  change ∑ i, listed y s k (f i).1 = 1
  by_cases b : k = 2
  · subst k
    rw [Fin.sum_univ_two] at h ⊢
    have e : (f 1).1 = 1-(f 0).1 := eq_sub_of_add_eq ((add_comm _ _).trans h)
    rw [e]
    exact (compare y s 2 (actual (f 0) rfl)).2.2.2
  · simp only [listed,if_neg b,← halved,← map_sum,h,sizeOne]

theorem menus (y s : Room) (h : chance y (screen s) = 1/2) :
    ∃ (m d : OccMs 2) (i : Fin m.1) (j : Fin d.1),
      m.1 = 2 ∧ d.1 = 3 ∧ m.2.1 i = d.2.1 j ∧
      (m.2.1 i).1 = 1-screen s ∧
      listed y s m.1 (m.2.1 i).1 = 3/4 ∧ listed y s d.1 (d.2.1 j).1 = 1/2 := by
  obtain ⟨⟨m,hm,e⟩,⟨d,hd,f⟩,_,_⟩ := lists s (a := 1/2) (by norm_num) (by norm_num)
  have b : (m.2.1 (Fin.cast hm.symm 0)).1 = 1-screen s := e 0
  have c : (d.2.1 (Fin.cast hd.symm 0)).1 = 1-screen s := f 0
  have q : chance s (screen s) = 0 := (halved s _).symm.trans (compatible (received s)).2
  have h' : chance y (1-screen s) = 1/2 := by
    rw [← halved,map_sub,sizeOne,halved,h]; norm_num
  have q' : chance s (1-screen s) = 1 := by
    rw [← halved,map_sub,sizeOne,halved,q,sub_zero]
  refine ⟨m,d,Fin.cast hm.symm 0,Fin.cast hd.symm 0,hm,hd,
    Subtype.ext (b.trans c.symm),b,?_,?_⟩
  · rw [b,hm]
    norm_num [listed,h',q',bias]
  · rw [c,hd]
    norm_num [listed,h']

end Seeker.Certain316
