/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_both_clocks_reverse_the_written_field_and_leave_every_paid_future_open_together
title: Waiting reverses the written field and preserves every future admission answer after the same source preparation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: Waiting reverses the written field and preserves every future admission answer after the same source preparation. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_any_actual_preparation_preserving_the_source_grid_up_to_turn_allows_both_clocks
import Theorems.Thm_APFSeeker_one_timing_reverses_the_entire_written_field_but_keeps_both_raw_memories

set_option autoImplicit false

namespace Seeker.Cross261

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

theorem half (x : Room) : spin 2 x = state (-1,0) x := by
  rw [show 2 = 1+1 from rfl,add,one,one]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change field _ (field _ _) = field _ _
      funext p q
      apply Prod.ext <;> apply TurnRule3.Num4.ext <;>
        simp [field,joint,num,TwoWays.cmul]
  · rfl

theorem delaySign (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (n : ℕ) :
    written (spin n (focused m false)) = spin 2 (written (spin n (focused m true))) ∧
    ready (spin n (focused m false)) = spin 2 (ready (spin n (focused m true))) := by
  have a : written (focused m false) = spin 2 (written (focused m true)) := by
    rw [half]
    exact (Write259.opposite C hc hr m).1
  have p (i : Bool) := (writing (focused m i) n (Write259.reached C hc hr m i).1.2.2.1).2.1
  have eq : written (spin n (focused m false)) = spin 2 (written (spin n (focused m true))) := by
    rw [p false,p true,a,← add,Nat.add_comm n 2,add]
  exact ⟨eq,congrArg ServingMotion.finish eq⟩

theorem reverseRun {g : Ctx} (v : Word Fr gTwo g) (x : Room) :
    (∃ y, Executes step v (spin 2 x) y) ↔ ∃ y, Executes step v x y := by
  constructor
  · rintro ⟨y,h⟩
    have p := move 2 v h
    rw [← add,show (2:ℕ)+2 = 4 by rfl,period] at p
    exact ⟨_,p⟩
  · rintro ⟨y,h⟩
    exact ⟨_,move 2 v h⟩

theorem future (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (w : W) (s : Room) (n : ℕ)
    (run : Executes step w (src m) s) (paid : charge w ⊆ keys)
    (link : s.1 = (spin n (src m)).1) {g : Ctx} (v : Word Fr gTwo g) :
    let path := fun i => (w.append (lastFlight i)).append Coupling.trial
    InClass C gTwo (src m) ⟨g,(path false).append v⟩ ↔
    InClass C gTwo (src m) ⟨g,(path true).append v⟩ := by
  intro path
  have p (i : Bool) : history C hr (src m) (path i) (ready (spin n (focused m i))) keys 3 :=
    (afterPrefix C hc hr m w s n run paid link i).2.2.2.2.2
  rw [(p false).2.2.2.2.2 v,(p true).2.2.2.2.2 v,(delaySign C hc hr m n).2,reverseRun]

end Seeker.Cross261
