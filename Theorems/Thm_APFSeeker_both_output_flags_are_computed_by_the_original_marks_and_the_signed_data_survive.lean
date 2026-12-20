/-
APF Foundation Ledger — private research, Seeker 317
name: APFSeeker_both_output_flags_are_computed_by_the_original_marks_and_the_signed_data_survive
title: The two flag cells detect exactly the nonzero port arrays and keep all sixteen data cells
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 231 and 231A, 232, 233, 261, 307, Sib 626 and master 36ec144.
statement: The two flag cells detect exactly the nonzero port arrays and keep all sixteen data cells. The original world is supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheTwoPortIndicatorsAndOneCommonReceiverRead
import Theorems.Thm_APFSeeker_one_native_fanout_reads_the_two_held_inputs_and_their_actual_feedback_outputs

set_option autoImplicit false

namespace Seeker.Meet317

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open APFMark.Inside (signZ drawCell knockFirstWire knockSecondWire)
open Seeker.Test231

theorem bit (s : Room) (n : ℕ) (i j : Fin 2) :
    see s (presentAt n i j) = false ↔
      asInt (see s (tap n i j)) (see s (tap (n+1) i j)) = 0 := by
  unfold presentAt
  change (!see s (eqSign _ _)) = false ↔ _
  rw [eqSignBit]
  cases see s (tap n i j) <;> cases see s (tap (n+1) i j) <;> decide

theorem noSignal (s : Room) (d : Bool) :
    lit (runAt flags s) d = false ↔ port s d = 0 := by
  have atFlag : lit (runAt flags s) d = see s (anyHere (if d then 2 else 0)) := by
    cases d <;> rfl
  have off (a b : Expr) : see s (.beside a b) = false ↔
      see s a = false ∧ see s b = false := by
    change (see s a || see s b) = false ↔ _
    cases see s a <;> cases see s b <;> decide
  rw [atFlag]
  simp only [anyHere,off,bit]
  constructor
  · rintro ⟨⟨a,b⟩,c,e⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact a
    · exact b
    · exact c
    · exact e
  · intro h
    have all (i j : Fin 2) : port s d i j = 0 := by rw [h]; rfl
    exact ⟨⟨all 0 0,all 0 1⟩,all 1 0,all 1 1⟩

theorem keptPort (s : Room) (d : Bool) :
    port (runAt flags s) d = port s d := by
  ext i j
  cases d <;> fin_cases i <;> fin_cases j <;> rfl

end Seeker.Meet317
