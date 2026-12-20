/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_a_list_dependent_change_of_binary_odds_preserves_zero_one_and_complements
title: A rival normalized rule keeps every binary support and certainty while the menu length remains visible
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: A rival normalized rule keeps every binary support and certainty while the menu length remains visible. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheCompleteHistoryReadingAtACertainReceiverCut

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

theorem biasOk {p q : ℝ} (a : 0 ≤ p) (b : p ≤ 1) (c : 0 ≤ q) :
    0 ≤ bias p q ∧ (0 < bias p q ↔ 0 < p) := by
  have h : 0 ≤ 2*q*(1-p) := mul_nonneg (by positivity) (sub_nonneg.mpr b)
  refine ⟨mul_nonneg a (add_nonneg a h),?_⟩
  constructor
  · intro t
    by_contra! u
    have e := le_antisymm u a
    rw [e,bias,zero_mul] at t
    exact lt_irrefl _ t
  · exact fun t => mul_pos t (add_pos_of_pos_of_nonneg t h)

theorem complements (p q : ℝ) : bias p q + bias (1-p) (1-q) = 1 := by
  unfold bias
  ring

theorem compare (y s : Room) (k : ℕ) {A : Mx 2} (a : valid A) :
    0 ≤ listed y s k A ∧
    (0 < listed y s k A ↔ 0 < chance y A) ∧
    (listed y s k A = 1 ↔ chance y A = 1) ∧
    listed y s k A + listed y s k (1-A) = 1 := by
  have bounds (u : Room) {E : Mx 2} (e : valid E) :
      0 ≤ chance u E ∧ chance u E ≤ 1 := by
    rw [← halved]; exact stateBounds (received u) e
  have sums (u : Room) : chance u (1-A) = 1-chance u A := by
    rw [← halved,map_sub,sizeOne,halved]
  have f {E : Mx 2} (e : valid E) :
      0 ≤ listed y s k E ∧ (0 < listed y s k E ↔ 0 < chance y E) := by
    unfold listed
    split
    · exact biasOk (bounds y e).1 (bounds y e).2 (bounds s e).1
    · exact ⟨(bounds y e).1,Iff.rfl⟩
  have z : listed y s k A + listed y s k (1-A) = 1 := by
    unfold listed
    rw [sums y,sums s]
    split
    · exact complements _ _
    · exact add_sub_cancel _ _
  refine ⟨(f a).1,(f a).2,?_,z⟩
  obtain ⟨b,c⟩ := f (flipValid a)
  rw [sums y] at c
  constructor
  · intro e
    by_contra h
    have g := c.mpr (sub_pos.mpr (lt_of_le_of_ne (bounds y a).2 h))
    linarith
  · intro e
    have g : ¬ 0 < listed y s k (1-A) := fun v => (by linarith [c.mp v] : False)
    linarith

end Seeker.Certain316
