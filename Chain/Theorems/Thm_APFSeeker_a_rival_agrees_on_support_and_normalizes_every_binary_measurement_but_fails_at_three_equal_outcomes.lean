/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_a_rival_agrees_on_support_and_normalizes_every_binary_measurement_but_fails_at_three_equal_outcomes
title: The same positive outcomes and every binary normalization leave a rival that fails on a represented triple
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: The same positive outcomes and every binary normalization leave a rival that fails on a represented triple. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OneBinaryReweightingOfAReceiverScore
import Theorems.Thm_APFSeeker_the_old_key_feasibility_condition_is_equivalent_to_the_complete_unit_fragment_law

set_option autoImplicit false

namespace Seeker.Odds313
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

theorem tilted {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    0 ≤ tilt p ∧ (0 < tilt p ↔ 0 < p) ∧ tilt p + tilt (1-p) = 1 := by
  have a : 0 < 3 - 2*p := by linarith
  refine ⟨mul_nonneg (sq_nonneg _) a.le,?_,?_⟩
  · constructor
    · intro h
      by_contra! q
      rw [le_antisymm q lo] at h
      norm_num [tilt] at h
    · exact fun h => mul_pos (pow_pos h 2) a
  · unfold tilt
    ring

theorem binaryRival (s : Room) {A : Mx 2} (a : valid A) :
    0 ≤ rival s A ∧ (0 < rival s A ↔ 0 < chance s A) ∧
      rival s A + rival s (1-A) = 1 := by
  have h : ∀ E, chance s E = state (received s).1 E := fun E => (halved s E).symm
  obtain ⟨l,u⟩ := stateBounds (received s) a
  simp only [rival,h,map_sub,(received s).2]
  exact tilted l u

theorem sameSupport {C : NNReal} (hc : 1 ≤ C) {hr : Respects C}
    {x s : Room} {w : Word Fr gTwo gTwo} (p : paid C hr x w s) :
    possible C x w (rival s) ∧
    ∀ r, remaining C x w ⟨gTwo,detector (patternOf r)⟩ ↔ 0 < rival s (screen r) := by
  have ok (r : Room) := (native hc p r).trans
    (binaryRival s (flipValid (rayData (received r)).2.2.1)).2.1.symm
  exact ⟨fun r => (ok r).mpr,ok⟩

theorem three (s : Room) :
    ∃ m : OccMs 2, m.1 = 3 ∧ (∀ i, chance s (m.2.1 i).1 = 1/3) ∧
      (∀ i, rival s (m.2.1 i).1 = 7/27) ∧ ∑ i, rival s (m.2.1 i).1 = 7/9 := by
  have unit : valid (1 : Mx 2) := ⟨PosSemidef.one,by rw [sub_self]; exact PosSemidef.zero⟩
  obtain ⟨e,he⟩ := available (by decide)
    (scaleValid unit (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num))
  have sum : ∑ _i : Fin 3, e.1 = 1 := by
    rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    norm_num
  have v : chance s e.1 = 1/3 := by
    rw [he,← halved,map_smul,sizeOne,smul_eq_mul,mul_one]
  have a : rival s e.1 = 7/27 := by norm_num [rival,v,tilt]
  refine ⟨⟨3,fun _ => e,sum⟩,rfl,fun _ => v,fun _ => a,?_⟩
  change ∑ _i : Fin 3, rival s e.1 = 7/9
  norm_num [a,Fin.sum_univ_succ]

end Seeker.Odds313
