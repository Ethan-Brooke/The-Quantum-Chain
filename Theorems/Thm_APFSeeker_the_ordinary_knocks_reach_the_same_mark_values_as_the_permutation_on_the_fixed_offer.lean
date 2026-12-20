/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_the_ordinary_knocks_reach_the_same_mark_values_as_the_permutation_on_the_fixed_offer
title: The original four mark knocks deliver all eighteen destination values on the fixed offer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: The original four mark knocks deliver all eighteen destination values on the fixed offer. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_fixed_wire_keeps_no_second_ring_form_and_delivers_the_turned_sign

set_option autoImplicit false

namespace Seeker.Persistence309
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Service097 (LocalWord)
open Seeker.Held094 (setWord94 setMemory94)
open Seeker.Families090 (cellTest90)
open Seeker.RingTest (state)
open Seeker.Five097
open Seeker.Groups097 (entry97 members97 phaseClass97 exactClass97 total97 companions97)
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Note156 (numbers)
open Seeker.Persistence308
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Held094 (bits94 memory94)

open APFMark.Inside

private theorem first9 (m n : Memory)
    (h : readsCell (firstOf m) = readsCell (firstOf n)) (i : Fin 9) :
    value (m.2 (⟨i.val,by omega⟩ : Fin 18)) = value (n.2 (⟨i.val,by omega⟩ : Fin 18)) := by
  have k := congrArg Prod.snd h
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrFun k 0
  · exact congrFun k 1
  · exact congrFun k 2
  · exact congrFun k 3
  · exact congrFun k 4
  · exact congrFun k 5
  · exact congrFun k 6
  · exact congrFun k 7

private theorem copyValue (m n : Memory) (h : readsCell (firstOf m) = readsCell (firstOf n))
    (j : Fin 18) : value ((delivered m).2 j) = value ((delivered n).2 j) := by
  have small : (sourceCell false true j).val < 9 :=
    (by decide +kernel : ∀ p, (sourceCell false true p).val < 9) j
  exact (congrArg value (cellOut m j)).trans
    ((first9 m n h ⟨_,small⟩).trans (congrArg value (cellOut n j)).symm)

theorem plainOutput (x y : D) (hx : group97 x = false) (hy : group97 y = true) :
    delivered (canonical97 x y) = output x y := by
  have k : group97 x = false := hx
  have point (j : Fin 18) :
      bits94 (state x) (state y) (sourceCell false true j) =
      bits94 (state (pair x y).1) (state (pair x y).2) j := by
    exact (by decide +kernel : ∀ i j : D, group97 i = false → group97 j = true →
      ∀ p : Fin 18, bits94 (state i) (state j) (sourceCell false true p) =
        bits94 (state (pair i j).1) (state (pair i j).2) p) x y k hy j
  exact Prod.ext rfl (funext fun j => (cellOut _ j).trans (congrArg normal (point j)))

theorem destValues (x y : D) (t : Bool) (hx : group97 x = false) (hy : group97 y = true)
    (j : Fin 18) :
    value ((destination x y t).2 j) = value ((result x y t t).2 j) := by
  have dx := (observedTurn x y t).1
  have dy := (Held094.decode94 (state (turn t x)) (state (turn t y))).1
  have h : readsCell (firstOf (feed x y t)) =
      readsCell (firstOf (canonical97 (turn t x) (turn t y))) := dx.trans dy.symm
  have eq := copyValue _ _ h j
  rw [plainOutput _ _ ((selectors t x).trans hx) ((selectors t y).trans hy)] at eq
  exact eq

end Seeker.Persistence309
