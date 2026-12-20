/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_the_fixed_wire_keeps_no_second_ring_form_and_delivers_the_turned_sign
title: The raw destination forgets the second ring and its values realize the turned pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: The raw destination forgets the second ring and its values realize the turned pair. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_two_mark_knocks_on_each_held_ring_reach_the_actual_half_turned_source
import Theorems.Thm_APFSeeker_the_common_exchange_commutes_with_the_raw_packing_and_the_source_can_be_held_before_it_moves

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

theorem cellOut (q : Memory) (j : Fin 18) :
    (delivered q).2 j = q.2 (sourceCell false true j) := by
  change drawCell _ q (.var (2+(sourceCell false true j).val)) = q.2 (sourceCell false true j)
  generalize sourceCell false true j = i
  fin_cases i <;> rfl

theorem noSecond (m n : Memory) (h : firstOf m = firstOf n) :
    delivered m = delivered n := by
  refine Prod.ext rfl ?_
  funext j
  have k : (firstOf m).2 = (firstOf n).2 := congrArg Prod.snd h
  have get (i : Fin 9) : m.2 (⟨i.val,by omega⟩ : Fin 18) = n.2 (⟨i.val,by omega⟩ : Fin 18) := by
    exact congrFun k i
  let idx := sourceCell false true j
  have small : idx.val < 9 :=
    (by decide +kernel : ∀ p, (sourceCell false true p).val < 9) j
  exact (cellOut m j).trans ((get ⟨idx.val,small⟩).trans (cellOut n j).symm)

end Seeker.Persistence309
