/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_changing_only_the_second_source_ring_leaves_the_same_complete_raw_output_after_the_four_knocks
title: The ordinary route erases the second component even at the full raw boundary
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: The ordinary route erases the second component even at the full raw boundary. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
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

private theorem onFirst (m n : Memory) (h : firstOf m = firstOf n) :
    firstOf (both m) = firstOf (both n) :=
  (parts m).1.trans ((congrArg (knockIn cellIn) h).trans (parts n).1.symm)

theorem copyForgets (m n : Memory) (t : Bool) (h : firstOf m = firstOf n) :
    delivered (acted t m) = delivered (acted t n) := by
  cases t
  · exact noSecond m n h
  · exact noSecond (both (both m)) (both (both n))
      (onFirst (both m) (both n) (onFirst m n h))

private theorem setupEq (x y v : D) :
    firstOf (canonical97 x y) = firstOf (canonical97 x v) := by
  have h : ∀ a b c : D, ∀ i : Fin 9,
      bits94 (state a) (state b) ⟨i.val,by omega⟩ =
        bits94 (state a) (state c) ⟨i.val,by omega⟩ := by decide +kernel
  exact Prod.ext (Eq.refl (fun _ : Fin 1 => marked))
    (funext fun i : Fin 9 => congrArg normal (h x y v i))

theorem forgottenRaw (x y v : D) (t : Bool) :
    destination x y t = destination x v t :=
  copyForgets (canonical97 x y) (canonical97 x v) t (setupEq x y v)

end Seeker.Persistence309
