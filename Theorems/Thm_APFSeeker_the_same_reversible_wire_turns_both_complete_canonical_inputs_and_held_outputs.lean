/-
APF Foundation Ledger — private research, Seeker 309
name: APFSeeker_the_same_reversible_wire_turns_both_complete_canonical_inputs_and_held_outputs
title: The exchange acts on all held source settings and both complete output rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master aa3b8fb, compact 097, 308 and the E4 half turn.
statement: The exchange acts on all held source settings and both complete output rings. The specified receiver uses the 097 family. The alternative packing is a control. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_native_wire_exchanges_the_two_halves_of_either_actual_modulator_and_is_its_own_inverse
import Theorems.Thm_APFSeeker_the_output_rings_are_a_faithful_held_encoding_of_the_symmetric_sign_and_follow_the_input_half_turn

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

private theorem table (x y : D) (l r : Bool) (j : Fin 18) :
    bits94 (state x) (state y) (perm l r j) =
    bits94 (state (turn l x)) (state (turn r y)) j := by
  cases l <;> cases r <;> revert j <;> decide +kernel +revert

theorem exactTurn (x y : D) (l r : Bool) :
    runWire _ (half l r) (canonical97 x y) = canonical97 (turn l x) (turn r y) := by
  rw [permutation]
  exact Prod.ext rfl (funext fun j => congrArg normal (table x y l r j))

theorem native (G : APFPaper6.TiedGrid.St) (x y : D) (l r : Bool) :
    Executes step (move l r) (G,canonical97 x y) (G,canonical97 (turn l x) (turn r y)) :=
  ⟨_,⟨trivial,rfl⟩,Prod.ext rfl (exactTurn x y l r)⟩

theorem bothEnds (x y : D) :
    runWire _ (half true true) (output x y) = output (rev x) (rev y) := by
  unfold output
  rw [exactTurn,follows]
  rfl

theorem selectors (l : Bool) (x : D) : group97 (turn l x) = group97 x := by
  exact (by decide +kernel : ∀ h z, group97 (turn h z) = group97 z) l x

theorem reversal (l : Bool) (x : D) : turn l (turn l x) = x := by
  exact (by decide +kernel : ∀ h z, turn h (turn h z) = z) l x

end Seeker.Persistence309
