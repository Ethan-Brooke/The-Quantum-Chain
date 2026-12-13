/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-12, pass 646; not gated, not reviewed)
name: APFOccupant_on_a_two_ring_context_the_heading_turn_and_one_rings_knock_are_holds_as_K2_types_them_and_respect_the_common_knock_the_mirror_and_the_half_move_do_not
title: On a two-ring context the heading turn and one ring's knock are holds as K2 types them, and respect the
 common knock; the mirror and the half move do not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-12 22:59 Pacific: "Two rings of a context in a single hold should be
 part of the def of hold?", and 23:02: "Yes", to this seat's offer to type the check. K2's typed hold
 (Def_APFPaper5_K2_Hold: IsHold, RearrangesFamily, KeepsTable) is said of a listed family of distinctions, with a
 permutation of the whole list. Here the list is a two-ring context's four outputs: ring A's marks 3 and 7, then
 ring B's. A state is read by its four outputs; on held rings the common knock sends each ring's (m3, m7) to
 (not m7, m3) (row 415's quarter turn).
status: PROVED (standard axioms).
statement: (1) Every rearrangement of the four outputs (a permutation of the list, each output turned over or not)
 is a hold as K2 types it, against the table that is c on the diagonal. (2) The heading turn (A's outputs take B's
 turned over; B's take A's) is such a rearrangement, and (3) it respects the common knock, and (4) read as the two
 rings' numbers (signs of marks 3 and 7) it is (z_A, z_B) to (-z_B, z_A). (5) The knock of ring A alone is such a
 rearrangement and respects the common knock. (6) Control: the mirror of ring A (mark 7 turned, nothing moved) is a
 rearrangement, so a hold as typed, but does not respect the common knock. (7) Control: the half move (the round on
 the two rings' marks 3 alone) is a rearrangement but does not respect the common knock.
note: By script (count_holds.py, not typed): of the 384 rearrangements exactly 32 respect the common knock, and they
 are the 32 monomial steps on the two ring numbers with unit entries: 16 keeping the rings (knocks of each), 16
 exchanging them (heading turns with knocks). So the typed hold, said of a context's listed outputs, admits the
 heading turn; with the common knock respected (R 177) it admits exactly these, and keeps the mirror out. That a
 hold is said of a context's outputs, and not of one ring's, is the reading the author asked about; this file
 types the check, it does not rule it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_Hold
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFOccupant.ContextHold

open APFPaper5.K2
open APFMark.Inside (signZ)

/-- **1.** Every rearrangement of the four outputs is a hold as K2 types it, against the table that is c on the
diagonal. -/
theorem every_rearrangement_of_the_outputs_is_a_hold_as_typed (σ : Equiv.Perm (Fin 4)) (flip : Fin 4 → Bool)
    (c : ℝ) :
    IsHold (fun (d : Fin 4) (x : Fin 4 → Bool) => x d) id (fun a b => if a = b then c else 0)
      (fun x i => xor (flip i) (x (σ i))) σ flip := by
  refine ⟨fun i x => rfl, fun a b => ?_⟩
  by_cases h : a = b
  · simp [h]
  · simp [h, σ.injective.ne h]

/-- **2.** The heading turn is a rearrangement of the outputs: A's take B's turned over, B's take A's. -/
theorem the_heading_turn_is_a_hold_as_typed (c : ℝ) :
    IsHold (fun (d : Fin 4) (x : Fin 4 → Bool) => x d) id (fun a b => if a = b then c else 0)
      (fun x i => xor (![true, true, false, false] i) (x ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) i)))
      (Equiv.swap 0 2 * Equiv.swap 1 3) ![true, true, false, false] :=
  every_rearrangement_of_the_outputs_is_a_hold_as_typed _ _ c

/-- **3.** The heading turn respects the common knock. -/
theorem the_heading_turn_respects_the_common_knock (x : Fin 4 → Bool) :
    (fun i => xor (![true, true, false, false] i)
        ((![!(x 1), x 0, !(x 3), x 2] : Fin 4 → Bool) ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) i))) =
      (fun (y : Fin 4 → Bool) => (![!(y 1), y 0, !(y 3), y 2] : Fin 4 → Bool))
        (fun i => xor (![true, true, false, false] i) (x ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) i))) := by
  funext i
  fin_cases i <;> simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]

/-- **4.** Read as the two rings' numbers, the heading turn sends (z_A, z_B) to (-z_B, z_A). -/
theorem the_heading_turn_read_as_the_ring_numbers (x : Fin 4 → Bool) :
    let y : Fin 4 → Bool := fun i => xor (![true, true, false, false] i) (x ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) i))
    ((signZ (y 0), signZ (y 1)), (signZ (y 2), signZ (y 3))) =
      ((-signZ (x 2), -signZ (x 3)), (signZ (x 0), signZ (x 1))) := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    simp [h0, h1, h2, h3, Equiv.swap_apply_def, signZ]

/-- **5.** The knock of ring A alone is a rearrangement (mark 3 takes mark 7 turned over, mark 7 takes mark 3)
and respects the common knock. -/
theorem the_knock_of_one_ring_is_a_hold_as_typed_and_respects_the_common_knock (c : ℝ) (x : Fin 4 → Bool) :
    IsHold (fun (d : Fin 4) (x : Fin 4 → Bool) => x d) id (fun a b => if a = b then c else 0)
        (fun x i => xor (![true, false, false, false] i) (x ((Equiv.swap 0 1 : Equiv.Perm (Fin 4)) i)))
        (Equiv.swap 0 1) ![true, false, false, false] ∧
      (fun i => xor (![true, false, false, false] i)
          ((![!(x 1), x 0, !(x 3), x 2] : Fin 4 → Bool) ((Equiv.swap 0 1 : Equiv.Perm (Fin 4)) i))) =
        (fun (y : Fin 4 → Bool) => (![!(y 1), y 0, !(y 3), y 2] : Fin 4 → Bool))
          (fun i => xor (![true, false, false, false] i) (x ((Equiv.swap 0 1 : Equiv.Perm (Fin 4)) i))) := by
  refine ⟨every_rearrangement_of_the_outputs_is_a_hold_as_typed _ _ c, ?_⟩
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]

/-- **6. Control: the mirror.** Mark 7 of ring A turned, nothing moved: a rearrangement, so a hold as typed, but
it does not respect the common knock. -/
theorem control_the_mirror_is_a_hold_as_typed_but_breaks_the_common_knock (c : ℝ) :
    IsHold (fun (d : Fin 4) (x : Fin 4 → Bool) => x d) id (fun a b => if a = b then c else 0)
        (fun x i => xor (![false, true, false, false] i) (x ((1 : Equiv.Perm (Fin 4)) i)))
        1 ![false, true, false, false] ∧
      (fun i => xor (![false, true, false, false] i)
          ((![!(false), false, !(false), false] : Fin 4 → Bool) ((1 : Equiv.Perm (Fin 4)) i))) ≠
        (fun (y : Fin 4 → Bool) => (![!(y 1), y 0, !(y 3), y 2] : Fin 4 → Bool))
          (fun i => xor (![false, true, false, false] i) ((fun _ => false : Fin 4 → Bool) ((1 : Equiv.Perm (Fin 4)) i))) := by
  refine ⟨every_rearrangement_of_the_outputs_is_a_hold_as_typed _ _ c, ?_⟩
  intro h
  have := congrFun h 0
  revert this
  decide

/-- **7. Control: the half move.** The round on the two rings' marks 3 alone (A's takes B's turned over, B's
takes A's, marks 7 kept): a rearrangement, but it does not respect the common knock. -/
theorem control_the_half_move_is_a_hold_as_typed_but_breaks_the_common_knock (c : ℝ) :
    IsHold (fun (d : Fin 4) (x : Fin 4 → Bool) => x d) id (fun a b => if a = b then c else 0)
        (fun x i => xor (![true, false, false, false] i) (x ((Equiv.swap 0 2 : Equiv.Perm (Fin 4)) i)))
        (Equiv.swap 0 2) ![true, false, false, false] ∧
      (fun i => xor (![true, false, false, false] i)
          ((![!(false), false, !(false), false] : Fin 4 → Bool) ((Equiv.swap 0 2 : Equiv.Perm (Fin 4)) i))) ≠
        (fun (y : Fin 4 → Bool) => (![!(y 1), y 0, !(y 3), y 2] : Fin 4 → Bool))
          (fun i => xor (![true, false, false, false] i) ((fun _ => false : Fin 4 → Bool) ((Equiv.swap 0 2 : Equiv.Perm (Fin 4)) i))) := by
  refine ⟨every_rearrangement_of_the_outputs_is_a_hold_as_typed _ _ c, ?_⟩
  intro h
  have := congrFun h 1
  revert this
  decide

end APFOccupant.ContextHold
