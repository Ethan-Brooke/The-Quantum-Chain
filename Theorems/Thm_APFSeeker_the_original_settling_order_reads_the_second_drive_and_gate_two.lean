/-
APF Foundation Ledger — private research, Seeker 293
name: APFSeeker_the_original_settling_order_reads_the_second_drive_and_gate_two
title: The original settling order reads the second drive and gate two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 194, 278, 291 and 292, master e6e14ea4.
statement: The original settling order reads the second drive and gate two. Original B06 trial and full union. No autonomous selection is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeekerHomeReferenceAndCompensatedKnock

set_option autoImplicit false

namespace Seeker.Home293

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (readCell)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Domain089 (context89)
open APFMark.Inside (twoModulators Wire runWire)
open Seeker.Destination291
open APFTwoG (NumG)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open Seeker.Orbit101 (laps101 room101)
open Seeker.Reference292

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

/-- With high drive the sweep clears gates 0 and 4 before updating 3 and 2. -/
theorem sweep (s : Room) :
    let t := Return.settle GateOrder.settlingOrder s
    value (t.2.2 9) = value (s.2.2 9) ∧
    (value (s.2.2 9) = true → value (t.2.2 12) = value (s.2.2 12)) := by
  refine ⟨rfl,?_⟩
  intro on
  let v := fun i : Fin 18 => value (s.2.2 i)
  let z := !(v 9 || v 17)
  let u := !((!(z || v 12)) || v 17)
  let r := !(v 9 || u)
  change (!(z || !(v 12 || r))) = v 12
  change v 9 = true at on
  unfold r u z
  simp [on]

theorem settled (s : Room) : raw (Return.settled s).2 ↔ raw s.2 := by
  have once (t : Room) : raw (Return.settle GateOrder.settlingOrder t).2 ↔ raw t.2 := by
    obtain ⟨d,g⟩ := sweep t
    unfold raw
    rw [d]
    exact and_congr_right fun e => by rw [g e]
  exact (once (Return.settle GateOrder.settlingOrder s)).trans (once s)

theorem source (m : Contact.Memory) :
    raw (Domain089.afterService89 m).2 ↔ raw m :=
  settled (Derivation.flatFinish m)

theorem sign (h : paired s a) : raw s.2 ↔ a.2 = 3 := by
  have drive : value (s.2.2 9) = Interface149.input a.2 := congrArg Prod.fst h.2
  have gate : value (s.2.2 12) = eight a.2 2 := congrFun (congrArg Prod.snd h.2) 2
  unfold raw
  rw [drive,gate]
  clear h drive gate
  rcases a with ⟨i,j⟩
  revert i j
  decide +kernel

theorem atHome (h : paired home a) : a.2 = 3 ↔ raw Pair083.named83 :=
  (sign h).symm.trans (source _)

end Seeker.Home293
