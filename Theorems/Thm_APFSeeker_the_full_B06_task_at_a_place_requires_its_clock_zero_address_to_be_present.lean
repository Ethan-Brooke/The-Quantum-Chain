/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_full_B06_task_at_a_place_requires_its_clock_zero_address_to_be_present
title: The full task and its designated physical carrier both require the actual opposed home entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: The full task and its designated physical carrier both require the actual opposed home entry. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheRelativeParityOfAPlaceAtEachClockAndWhatThePairBookCanHold

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)

open Seeker.Return (cls)
variable {C : NNReal} {hr : Respects C} {p : V3} {s : Room}

theorem needsBook (h : servedAt C hr p s) : s.1.1 (pairKey p) = true := by
  let e := Retarget.tasks C hr gTwo
  have inside : e.symm (dGridTwo p) ∈ (alignTwo C hr p).carried :=
    Finset.mem_map.mpr ⟨dGridTwo p,Finset.mem_insert_self ..,rfl⟩
  exact h _ inside

theorem onCarrier (e : cls C s = (alignTwo C hr p).carrier) : servedAt C hr p s := by
  intro t mem
  rw [e]
  exact (alignTwo C hr p).active t mem

theorem absent (C : NNReal) (hr : Respects C) (p : V3) (s : Room)
    (off : s.1.1 (pairKey p) = false) :
    ¬ servedAt C hr p s ∧ cls C s ≠ (alignTwo C hr p).carrier ∧
    ¬ runs (.grid APFMark.Inside.twoModulators (.rdPair (0,0) p false)) s := by
  have fail : ¬ servedAt C hr p s :=
    fun ok => Bool.false_ne_true (off.symm.trans (needsBook ok))
  exact ⟨fail,fun e => fail (onCarrier e),fun ok => Bool.false_ne_true (off.symm.trans ok)⟩

end Seeker.Clock200
