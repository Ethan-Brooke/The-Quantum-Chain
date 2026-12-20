/-
APF Foundation Ledger — private research, Seeker 316
name: APFSeeker_a_fixed_complete_effect_assignment_satisfying_the_blocked_controls_has_the_ordinary_later_readings
title: Three blocked controls fix the complete assignment at the certain preparation without any equality of odds
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, Seeker 313 to 315 and master 0efac2a.
statement: Three blocked controls fix the complete assignment at the certain preparation without any equality of odds. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_short_complete_lists_and_a_single_physical_exclusion_determine_all_later_readings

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

theorem nonnegative (s : Room) {A : Mx 2} (a : valid A) :
    0 ≤ chance s A ∧ chance s A ≤ 1 := by
  rw [← halved]
  exact stateBounds (received s) a

theorem sumReading (s : Room) (F : Mx 2 → Mx 2) (m : OccMs 2) :
    ∑ i, chance s (F (m.2.1 i).1) = chance s (total F m) := by
  simp only [← halved,total,map_sum]

theorem fixedAtControl (hc : 1 ≤ C) (p : paid C hr x w s)
    {n k : ℕ} {F : Mx 2 → Mx 2} (h : checks C x w s n k F)
    {A : Mx 2} (a : valid A) :
    chance (opposite s) (F A) = chance (atControl s n) A := by
  let J := fun E => chance (opposite s) (F E)
  let out := fun m => chance (opposite s) (1-total F m)
  have g : booked C x (controlEnd w s n) (atControl s n) J out := by
    refine ⟨?_,h.2.2⟩
    intro m _
    refine ⟨fun i => (nonnegative _ (h.1 _ (actual (m.2.1 i) rfl))).1,?_⟩
    unfold J out
    rw [sumReading,← halved,← halved,map_sub,sizeOne,sub_add_cancel]
  exact atBranch hc p n k g
    (fun m hm => (nonnegative _ (flipValid (h.2.1 m hm).1)).1)
    (fun m hm => (h.2.1 m hm).2.2) A a

theorem fixedTable (hc : 1 ≤ C) (p : paid C hr x w s)
    {n k : ℕ} {F : Mx 2 → Mx 2} (h : checks C x w s n k F)
    {A : Mx 2} (a : valid A) :
    F A = pull s n A := by
  have h0 : small (fun B => chance s (F B) + chance s B) := by
    intro m hm
    have z := h.2.1 m hm
    have eq := (identified hc p z.1 z.2.1 z.2.2).1
    refine ⟨fun i => add_nonneg (nonnegative _ (h.1 _ (actual (m.2.1 i) rfl))).1
      (nonnegative _ (actual (m.2.1 i) rfl)).1,?_⟩
    rw [Finset.sum_add_distrib,sumReading,eq,zero,zero_add]
    simp only [← halved,← map_sum,m.2.2,sizeOne]
  have b := (binary (by decide) h0 a).2.2
  have c : chance s (1-A) = 1-chance s A := by rw [← halved,map_sub,sizeOne,halved]
  have d : chance s (F A) = 0 := by
    linarith [(nonnegative s (h.1 _ a)).1,(nonnegative s (h.1 _ (flipValid a))).1]
  rw [thin p (h.1 _ a) d,fixedAtControl hc p h a]
  rfl

end Seeker.Certain316
