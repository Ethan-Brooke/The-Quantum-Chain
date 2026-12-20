/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_the_same_captured_marks_allow_exactly_one_positive_read_and_the_grid_can_still_tick
title: From the original capture a unique positive mark read runs and either clock path can follow
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: From the original capture a unique positive mark read runs and either clock path can follow. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoPositiveReadsInsideTheOriginalComparison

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
open Seeker.Arrival255

theorem watchCost (b : Bool) : charge (watch b) = ∅ := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.read APFMark.Inside.twoModulators
    (if b then 0 else 1))) ∪ ∅ = ∅
  rw [Finset.union_empty]
  rfl

theorem watchRoom (s y : Room) (b : Bool) :
    Executes step (watch b) s y ↔
    LawsOfForm.value (s.2.1 (if b then 0 else 1)) = true ∧ y = s := by
  constructor
  · rintro ⟨_,⟨v,rfl⟩,h⟩
    exact ⟨v,h.symm⟩
  · rintro ⟨v,h⟩
    exact ⟨s,⟨v,rfl⟩,h.symm⟩

theorem watchAt (x y : Room) (b : Bool) :
    Executes step (watch b) (captured x) y ↔ tag x = b ∧ y = captured x := by
  obtain ⟨_,_,_,_,_,l,r⟩ := enter x
  rw [watchRoom]
  refine and_congr ?_ Iff.rfl
  cases b
  · change LawsOfForm.value ((captured x).2.1 1) = true ↔ tag x = false
    rw [r]
    cases tag x <;> decide
  · exact (congrArg (fun v => v = true) l).to_iff

end Seeker.Start256
