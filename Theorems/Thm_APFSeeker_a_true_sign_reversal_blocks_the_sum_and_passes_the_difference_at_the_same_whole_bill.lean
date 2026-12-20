/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_a_true_sign_reversal_blocks_the_sum_and_passes_the_difference_at_the_same_whole_bill
title: On the same held source a genuine reversal of one bank cancels every sum entry and permits the difference read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: On the same held source a genuine reversal of one bank cancels every sum entry and permits the difference read. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheRawOppositionControlAtTheSameReceiver
import Theorems.Thm_APFSeeker_the_sum_and_difference_of_a_sign_pair_and_its_double_turn_have_opposite_nonzero_minors

set_option autoImplicit false

namespace Seeker.Meet317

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
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem invertBank (s : Room) :
    limbs (runAt negateBank s) 0 = limbs s 0 ∧
    limbs (runAt negateBank s) 1 = -limbs s 1 := by
  constructor
  · ext i j
    unfold limbs negateBank
    rw [takeSlot _ _ 0 (by decide)]
    rfl
  · ext i j
    unfold limbs negateBank
    rw [takeSlot _ _ 1 (by decide)]
    change (if see s (.cross (tap 1 i j)) then (1:ℤ) else -1) = -limbs s 1 i j
    rw [invert]
    unfold limbs
    cases see s (tap 1 i j) <;> rfl

theorem inverted (p : paid C hr x w s) :
    let A := joint s.2
    let v := opposition w
    let t := opposed s
    Persistence307.paid C hr x v t ∧
    port t false = 0 ∧ port t true = A + A ∧
    (¬ InClass C gTwo x ⟨gTwo,v.append (read false)⟩) ∧
    Persistence307.paid C hr x (v.append (read true)) (seen true t) := by
  intro A v t
  have f := (paidCuts p false false).1
  have u := applyWire f negateBank (fun _ => rfl)
  have m := applyWire u meet (fun _ => rfl)
  have r : Persistence307.paid C hr x v t := applyWire m flags (fun _ => rfl)
  obtain ⟨l,q⟩ := together false false s p.2.2.1.2.2
  obtain ⟨i,j⟩ := invertBank (banks false false s)
  have e : limbs (negative s) 0 = A := i.trans l
  have g : limbs (negative s) 1 = -A := j.trans (congrArg Neg.neg q)
  obtain ⟨sum,diff⟩ := addSub (negative s)
  rw [e,g,add_neg_cancel] at sum
  rw [e,g,sub_neg_eq_add] at diff
  have off : lit t false = false := (noSignal _ false).mpr sum
  have on : lit t true = true := by
    apply Bool.eq_true_of_not_eq_false
    intro no
    have zero : A + A = 0 := diff.symm.trans ((noSignal _ true).mp no)
    have old := (outputs false false s p.2.2.1.2.2).1
    have bad : port (output false false s) false = 0 :=
      (keptPort _ false).symm.trans (old.trans zero)
    have neg := (noSignal _ false).mpr bad
    exact Bool.false_ne_true (neg.symm.trans (answers false false s p.2.2.1.2.2).1)
  exact ⟨r,(keptPort _ _).trans sum,(keptPort _ _).trans diff,
    fun h => Bool.false_ne_true (off.symm.trans ((askFlag r false).1.mp h)),
    (askFlag r true).2 on⟩

end Seeker.Meet317
