/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_a_positive_cell_read_only_restricts_admission_for_every_continuation_after_capture
title: Exact effect of either positive read on any future word and its complete admission
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: Exact effect of either positive read on any future word and its complete admission. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_captured_marks_allow_exactly_one_positive_read_and_the_grid_can_still_tick

set_option autoImplicit false

namespace Seeker.Start256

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
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255

theorem splitAfter {g : Ctx} {w : W} {x y : Room} (e : Executes step w x y)
    (v : Word Fr gTwo g) (z : St g) :
    Executes step (w.append v) x z ↔ Executes step v y z := by
  rw [executes_append]
  constructor
  · rintro ⟨t,p,q⟩
    have k : t = y := (Pair083.reached83 w p).symm.trans (Pair083.reached83 w e)
    exact k ▸ q
  · intro h
    exact ⟨_,e,h⟩

theorem readThen {g : Ctx} (x : Room) (b : Bool) (v : Word Fr gTwo g) (y : St g) :
    Executes step (onset.append ((watch b).append v)) x y ↔
    tag x = b ∧ Executes step (onset.append v) x y := by
  rw [splitAfter (enter x).1,splitAfter (enter x).1,executes_append]
  constructor
  · rintro ⟨z,h,p⟩
    obtain ⟨e,rfl⟩ := (watchAt x z b).mp h
    exact ⟨e,p⟩
  · rintro ⟨e,h⟩
    exact ⟨_,(watchAt x _ b).mpr ⟨e,rfl⟩,h⟩

theorem samePrice {g : Ctx} (b : Bool) (v : Word Fr gTwo g) :
    charge (onset.append ((watch b).append v)) = charge (onset.append v) := by
  rw [charge_append,charge_append,watchCost,Finset.empty_union,charge_append]

theorem readAdmission {g : Ctx} (C : NNReal) (x : Room) (b : Bool) (v : Word Fr gTwo g) :
    InClass C gTwo x ⟨g,onset.append ((watch b).append v)⟩ ↔
    tag x = b ∧ InClass C gTwo x ⟨g,onset.append v⟩ := by
  change ((∃ y, Executes step (onset.append ((watch b).append v)) x y) ∧
    calibration gTwo (charge (onset.append ((watch b).append v))) ≤ cap C gTwo) ↔
    tag x = b ∧ (∃ y, Executes step (onset.append v) x y) ∧
      calibration gTwo (charge (onset.append v)) ≤ cap C gTwo
  simp only [readThen,samePrice,exists_and_left,and_assoc]

end Seeker.Start256
