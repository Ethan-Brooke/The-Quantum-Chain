/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_the_quarter_turn_on_the_two_signs_is_an_original_wire_and_keeps_no_new_key
title: A simultaneous output turn runs on the first ring without changing a listed side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The native wire test for kept sides and the two off-list signs.
statement: The selected word acts on the original memory. It preserves the other ring, first input, grid and listed cells. This is an available intervention.
-/
import Definitions.Def_APFSeeker_TheOriginalContactWordsOnTheTwoOutputSigns

set_option autoImplicit false

namespace Seeker.Origin188

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)



theorem turnKeys : keptFrag gTwo gTwo gTwo turn = ∅ := by
  have noKey : APFMark.Words.keptFrag twoModulators twoModulators twoModulators
      (.wire twoModulators turnWire) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨z,hz⟩ := (APFMark.Words.what_a_wire_keeps _ _ _).1 hi
    fin_cases i <;> exact hz rfl
  change (APFMark.Words.keptFrag _ _ _ (.wire _ turnWire)).map (inrE gTwo) = _
  rw [noKey,Finset.map_empty]

theorem turnFirst (s : Room) :
    context89 (act turn s).2 0 =
      ((context89 s.2 0).1,op 2 (context89 s.2 0).2) := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> rfl

theorem turnWord (s : Room) :
    Executes step (Word.single turn) s (act turn s) ∧
    charge (Word.single turn) ⊆ keys ∧
    (act turn s).1 = s.1 ∧ (act turn s).2.1 = s.2.1 ∧
    context89 (act turn s).2 1 = context89 s.2 1 := by
  have cheap : charge (Word.single turn) ⊆ keys := by
    change keptFrag _ _ _ turn ∪ ∅ ⊆ _
    rw [turnKeys,Finset.empty_union]
    exact Finset.empty_subset _
  refine ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,cheap,rfl,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl

end Seeker.Origin188
