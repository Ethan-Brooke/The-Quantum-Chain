/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_the_fixed_assignment_exists_and_every_short_control_check_has_an_exact_converse
title: The unique rule for complete effects passes every check and sends every later list to an actual earlier measurement
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: The unique rule for complete effects passes every check and sends every later list to an actual earlier measurement. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_fixed_complete_effect_assignment_satisfying_the_blocked_controls_has_the_ordinary_later_readings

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

variable {C : NNReal} {hr : Respects C} {x s y z : Room} {w v : Offer}

theorem totalOf (s : Room) (n : ℕ) (m : OccMs 2) :
    total (pull s n) m = screen s := by
  unfold total pull
  rw [← Finset.sum_smul]
  simp only [← halved,← map_sum,m.2.2,sizeOne,one_smul]

theorem pullValid (s : Room) (n : ℕ) {A : Mx 2} (a : valid A) :
    valid (pull s n A) := by
  have b := nonnegative (atControl s n) a
  exact scaleValid (flipValid (rayData (received s)).2.2.1) b.1 b.2

theorem score (r s : Room) (n : ℕ) (A : Mx 2) :
    chance r (pull s n A) = chance r (screen s) * chance (atControl s n) A := by
  rw [pull,← halved,map_smul,halved,smul_eq_mul,mul_comm]

theorem existence (p : paid C hr x w s) (n k : ℕ) :
    checks C x w s n k (pull s n) := by
  refine ⟨fun _ => pullValid s n,?_,?_⟩
  · intro m _
    rw [totalOf,zero,← halved (opposite s),map_sub,sizeOne,halved,one p,sub_self]
    exact ⟨flipValid (rayData (received s)).2.2.1,
      fun h => (lt_irrefl _ h).elim,fun h => (lt_irrefl _ h).elim⟩
  · rw [score,zero,mul_zero]
    exact fun h => (lt_irrefl _ h).elim

theorem actualList (s : Room) (n : ℕ) (m : OccMs 2) :
    ∃ (r : OccEf 2) (f : Fin m.1 → OccEf 2),
      r.1 = 1-screen s ∧ (∀ i, (f i).1 = pull s n (m.2.1 i).1) ∧
      (∑ i : Fin (m.1 + 1), (Fin.cons (α := fun _ => OccEf 2) r f i).1) = 1 := by
  obtain ⟨r,h⟩ := available (by decide) (flipValid (flipValid (rayData (received s)).2.2.1))
  have u (i : Fin m.1) := available (by decide) (pullValid s n (actual (m.2.1 i) rfl))
  choose f hf using u
  refine ⟨r,f,h,hf,?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,h,hf]
  exact (congrArg (fun d => 1-screen s + d) (totalOf s n m)).trans (sub_add_cancel _ _)

end Seeker.Certain316
