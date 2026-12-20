/-
APF Foundation Ledger — private research, Seeker 292
name: APFSeeker_the_contact_restores_the_held_pair_and_the_original_paid_future
title: The contact restores the held pair and the original paid future
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 221, 278 and 291, master e6e14ea4.
statement: The contact restores the held pair and the original paid future. The original mark receiver and the supplied one-way model have different operations.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_reading_the_two_outputs_in_order_keeps_the_entire_spent_union

set_option autoImplicit false

namespace Seeker.Reference292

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

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem restored (h : paired s a) : paired (finish s) a := by
  obtain ⟨x,y,_,_⟩ := onPins h
  have zero : value ((finish s).2.2 1) = eight a.1 0 := by
    change (!(!value (s.2.2 4) || !(!value (s.2.2 8)))) = _
    rw [x,y]
    generalize a.1 = k
    fin_cases k <;> rfl
  have one : value ((finish s).2.2 2) = eight a.1 1 := by
    change (!(!value (s.2.2 4) || !value (s.2.2 8))) = _
    rw [x,y]
    generalize a.1 = k
    fin_cases k <;> rfl
  have d := congrArg Prod.fst h.1
  refine ⟨Prod.ext d ?_,?_⟩
  · funext i
    have p := congrArg Prod.snd h.1
    fin_cases i
    · exact zero
    · exact one
    · exact congrFun p 2
    · exact congrFun p 3
    · exact congrFun p 4
    · exact congrFun p 5
    · exact congrFun p 6
    · exact congrFun p 7
  · exact ((preservesSigns (flags s) true).2.2.2.1.trans
      (preservesSigns s false).2.2.2.1).trans h.2

theorem reset (h : served C hr b w s a) {v : LocalWord}
    (live : Complete C hr b v (flags s)) :
    served C hr b (v.append (pulse true)) (finish s) a ∧
    Withdraw191.joined C hr b w (v.append (pulse true)) s (finish s) := by
  have l : ∀ i, value ((flags s).2.1 i) = true := by
    unfold flags
    rw [(preservesSigns s false).2.1]
    exact h.2.1
  have e : ∀ i, value ((finish s).2.1 i) = true := by
    unfold finish
    rw [(preservesSigns (flags s) true).2.1]
    exact l
  have d : served C hr b (v.append (pulse true)) (finish s) a :=
    ⟨appendPulse live l true,e,restored h.2.2⟩
  exact ⟨d,coincide h d rfl⟩

/-- The unguarded comparison and reset run on every held pair. -/
theorem total (h : served C hr b w s a) :
    Complete C hr b (w.append (pulse false)) (flags s) ∧
    served C hr b ((w.append (pulse false)).append (pulse true)) (finish s) a ∧
    Withdraw191.joined C hr b w ((w.append (pulse false)).append (pulse true)) s (finish s) :=
  ⟨(stamp h).1,reset h (stamp h).1⟩

end Seeker.Reference292
