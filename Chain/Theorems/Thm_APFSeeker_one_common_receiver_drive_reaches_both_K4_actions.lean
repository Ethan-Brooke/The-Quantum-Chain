/-
APF Foundation Ledger — private research, Seeker 224
name: APFSeeker_one_common_receiver_drive_reaches_both_K4_actions
title: A common receiver word produces the full field on both orders and leaves the earlier way entry readable
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, Paper 1 Supplement v9.28, Split146, Homes223.
statement: A common receiver word produces the full field on both orders and leaves the earlier way entry readable. The first registration is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_way_projection_already_gives_the_exact_product
import Theorems.Thm_APFSeeker_the_first_registration_selects_the_unique_positive_read_at_five_keys

set_option autoImplicit false

namespace Seeker.First224

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Pair083 (named83)
open Seeker.Price086 (bill86)
open Seeker.Homes223 (ready setup turned kick)
open Seeker.Split146 (pre gain key packetKey)
open Seeker.TwoHomes145 (extra)

theorem finalBit (a tag : Bool) (m : Memory) :
    (finish a tag m).1.1 (key false) = true ↔ a = false := by
  change Function.update (cut a m).1.1 (key true) true (key false) = true ↔ _
  rw [Function.update_of_ne (by decide : key false ≠ key true),bit,eq_comm]

theorem different (tag : Bool) (m : Memory) :
    sameExcept (finish true tag m) (finish false tag m) := by
  refine ⟨?_,rfl,?_⟩
  · change turnField (normalized true m).1.2 = turnField (normalized false m).1.2
    rw [normalizedField,normalizedField]
  · intro k h
    change (normalized true m).1.1 k = (normalized false m).1.1 k
    rw [repeatFirst,otherFirst]
    change _ = Function.update (cut true m).1.1 (key false) true k
    rw [Function.update_of_ne h]

theorem driveRun (a tag : Bool) (m : Memory) :
    Executes step (drive tag) (cut a m) (finish a tag m) := by
  have bitOn : (normalized a m).1.1 (key true) = true := by
    change Function.update (cut a m).1.1 (key true) true (key true) = true
    exact Function.update_self ..
  exact (executes_append step _ _ _ _).mpr
    ⟨ready (normalized a m),(executes_append step _ _ _ _).mpr
      ⟨_,available m a,(Held094.setMemory94 _ _ _).1⟩,Homes223.kickRuns true tag _ bitOn⟩

theorem tasks (C : NNReal) (hr : Respects C) (a tag : Bool) (m : Memory) :
    Homes223.full C hr (normalized a m) ∧ Homes223.full C hr (ready (normalized a m)) ∧
    Homes223.full C hr (finish a tag m) := by
  have t : Homes223.full C hr (normalized a m) := by
    cases a
    · rw [otherFirst]
      exact Split146.fieldTasks C hr m
    · rw [repeatFirst]
      exact firstTask C hr true m
  refine ⟨t,Homes223.preserve C hr _ _ t rfl (fun _ => rfl),
    Homes223.preserve C hr _ _ t rfl ?_⟩
  intro i
  change value ((Homes223.retag tag (ready (normalized a m)).2).1 i) = true
  rw [Homes223.retained]
  rfl

theorem result (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (a tag : Bool) (m : Memory) :
    let z := finish a tag m
    z.1.2 = Seeker.SourceJoin146.composite (Homes223.l a tag) (Homes223.r a tag) ∧
    (∀ p q, Homes223.toJ (z.1.2 p q) =
      APFTwoG.TwoWays.pairOf (Homes223.toN (Homes223.left (Homes223.l a tag) p))
        (Homes223.toN (Homes223.right (Homes223.r a tag) q))) ∧
    (∀ j, held (context89 z.2 j)) ∧
    scoreJM (Sheet222.joint z.2) Sheet222.ref = if tag then 2 else -2 := by
  intro z
  let s := normalized a m
  have pair : (ready s).1.2 = SourceJoin146.composite
      (SourceJoin146.start true) (SourceJoin146.start false) := by
    obtain ⟨_,_,_,_,_,_,_,p,_⟩ := SourceJoin146.original C hc hr true true m []
    exact (normalizedField a m).trans p
  exact ⟨Homes223.product a tag (ready s) pair,Homes223.onTwoG a tag (ready s) pair,
    (Homes223.compensation tag _ Homes223.baseHeld).1,Homes223.markScore tag s⟩

theorem paid (a tag : Bool) :
    charge (path a tag) = used a ∧ calibration gTwo (used a) = (if a then 5 else 6) := by
  have first : five a ∪ {packetKey true} = used a := by
    cases a <;> simp [used,five,spent,Finset.insert_comm]
  have sub : charge (kick true tag) ⊆ used a := by
    rw [Homes223.cost]
    cases a <;> simp only [used,five,spent,if_true,Bool.false_eq_true,if_false] <;>
      rw [show keys = resource gTwo (pKeepTwo site).val from rfl,
        ServingMotion.original_records] <;> decide
  have sub2 : charge setup ⊆ used a := Finset.Subset.trans (Homes223.setupSubset true tag) sub
  constructor
  · rw [path,charge_append,(price a).1,drive,charge_append,charge_append,
      Split146.chargeGet,← Finset.union_assoc,← Finset.union_assoc,
      first,Finset.union_eq_left.mpr sub2,Finset.union_eq_left.mpr sub]
  · cases a
    · exact Split146.size
    · exact (price true).2

end Seeker.First224
