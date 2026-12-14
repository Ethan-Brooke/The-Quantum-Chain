/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_side_by_side_on_the_grid_worlds_field_every_fragment_acts_on_the_field_part_by_part_and_only_what_runs_and_the_records_do_not_add
title: Side by side on the grid world's field. Every fragment acts on the field part by part; only what runs, and the
 records, do not add
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 07:05: "Seekers got work that related to this", of F1's third clause, side by
 side. Seeker 146 (Closet 6d6deb2): on one original B06 trial each of two homes moves its own factor of one shared
 field by a native lap (three ticks), the other factor stays, and the two moves commute; SourceMap146.lap: the gain
 commutes with the lap. Used: the master's grid world (APFPaper6.MarkGrid: tickField, onlyAt, made, act, runs, Fr;
 MarkWorld.relay, partOn, SideOpen) and the master's sum on a way's number (APFPaper6.TurnRule3, the Ring Num4).
status: THEOREMS. Not a ruling.
statement: in words. The grid world is the master's world of marks on the grid: a raw state is the records and a
 two-part number at each place (a field), and its fragments are a reading, a making and a record of the rule (a tick).
 1. (relay_add, tickField_add) The rule's turn onto the next axis, and so a tick of the whole field, takes the sum of
    two fields to the sum of their ticks.
 2. (onlyAt_add, made_field_add) A making keeps the part at its place on the heading gained: it too takes a sum to the
    sum.
 3. (every_fragment_acts_on_the_field_side_by_side) So every fragment of the grid world, run on records r with the
    field psi plus phi, leaves the field it leaves on psi plus the field it leaves on phi; and
    (the_records_a_fragment_leaves_do_not_read_the_field) the records it leaves do not depend on the field.
 4. (a_family_of_fields_steps_as_its_members_summed) A family of fields, laid side by side as their sum, steps as its
    members stepped, summed.
 5. (what_runs_does_not_add) Control: whether a making runs does not go side by side: a field and its reverse each
    let it run, and their sum, nothing, does not.
 So on the grid world's field, F1's third clause, side by side, holds by the world's own rule: each fragment is a
 map of fields that adds. Not by this file: side by side for what runs (the fragments' conditions) and for the
 records, which are readings; families of held contexts (row 562's held families), whose members are held rings,
 not fields; and the binding of a family's members to packets of this field (record 155, record 156).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Definitions.Def_APFPaper6_AWaysNumberAsAMemberOfARing

set_option autoImplicit false

namespace APFSib.MobiusOccupant.GridSideBySide

open APFPaper6 APFPaper6.TurnRule3 APFPaper6.MarkGrid

theorem num4_add_r (q q' : Num4) : (q + q').r = q.r + q'.r := rfl
theorem num4_add_x (q q' : Num4) : (q + q').x = q.x + q'.x := rfl
theorem num4_add_y (q q' : Num4) : (q + q').y = q.y + q'.y := rfl
theorem num4_add_z (q q' : Num4) : (q + q').z = q.z + q'.z := rfl

/-- 1. The rule's turn onto the next axis takes a sum to the sum. -/
theorem relay_add (q q' : Num4) : MarkWorld.relay (q + q') = MarkWorld.relay q + MarkWorld.relay q' := by
  apply Num4.ext <;> simp only [MarkWorld.relay, num4_add_r, num4_add_x, num4_add_y, num4_add_z] <;> ring

/-- 1. A tick of the whole field takes the sum of two fields to the sum of their ticks. -/
theorem tickField_add (k : Fin 3) (ψ φ : V3 → Num4) :
    tickField k (ψ + φ) = tickField k ψ + tickField k φ := by
  funext p
  simp only [tickField, Pi.add_apply, relay_add]
  rfl

theorem num4_zero : (0 : Num4) = ⟨0, 0, 0, 0⟩ := rfl

/-- 2. Keeping one place's number takes a sum to the sum. -/
theorem onlyAt_add (c : V3) (q q' : Num4) : onlyAt c (q + q') = onlyAt c q + onlyAt c q' := by
  funext p
  simp only [onlyAt, Pi.add_apply]
  split_ifs
  · rfl
  · apply Num4.ext <;> simp [num4_add_r, num4_add_x, num4_add_y, num4_add_z]

theorem partOn_add (s : Bool) (q q' : Num4) :
    MarkWorld.partOn s (q + q') = MarkWorld.partOn s q + MarkWorld.partOn s q' := by
  cases s <;> apply Num4.ext <;> simp [MarkWorld.partOn, num4_add_r, num4_add_x, num4_add_y, num4_add_z]

/-- 2. A making takes a sum to the sum. -/
theorem made_field_add (p : V3) (k : Fin 3) (s : Bool) (r : Rc → Bool) (ψ φ : V3 → Num4) :
    (made p k s (r, ψ + φ)).2 = (made p k s (r, ψ)).2 + (made p k s (r, φ)).2 := by
  simp only [made, Pi.add_apply, partOn_add, onlyAt_add]

/-- 3. Every fragment acts on the field side by side. -/
theorem every_fragment_acts_on_the_field_side_by_side {g h : Fin 3} (f : Fr g h) (r : Rc → Bool)
    (ψ φ : V3 → Num4) : (act f (r, ψ + φ)).2 = (act f (r, ψ)).2 + (act f (r, φ)).2 := by
  cases f with
  | rd => rfl
  | mk p _ s => exact made_field_add p g s r ψ φ
  | tick => exact tickField_add (g + 1) ψ φ

/-- 3. The records a fragment leaves do not read the field. -/
theorem the_records_a_fragment_leaves_do_not_read_the_field {g h : Fin 3} (f : Fr g h) (r : Rc → Bool)
    (ψ φ : V3 → Num4) : (act f (r, ψ)).1 = (act f (r, φ)).1 := by
  cases f <;> rfl

/-- 4. A fragment leaves no field where there was none. -/
theorem a_fragment_leaves_no_field_on_no_field {g h : Fin 3} (f : Fr g h) (r : Rc → Bool) :
    (act f (r, 0)).2 = 0 := by
  have h0 := every_fragment_acts_on_the_field_side_by_side f r 0 0
  rw [add_zero] at h0
  exact add_left_cancel (h0.symm.trans (add_zero _).symm)

/-- 4. A family of fields, laid side by side as their sum, steps as its members stepped, summed. -/
theorem a_family_of_fields_steps_as_its_members_summed {g h : Fin 3} (f : Fr g h) (r : Rc → Bool)
    (fam : List (V3 → Num4)) : (act f (r, fam.sum)).2 = (fam.map fun ψ => (act f (r, ψ)).2).sum := by
  induction fam with
  | nil => simpa only [List.sum_nil, List.map_nil] using a_fragment_leaves_no_field_on_no_field f r
  | cons ψ rest ih =>
    rw [List.sum_cons, every_fragment_acts_on_the_field_side_by_side, ih, List.map_cons, List.sum_cons]

/-- 5. Control: whether a making runs does not go side by side. -/
theorem what_runs_does_not_add (p : V3) (k : Fin 3) (r : Rc → Bool) :
    runs (Fr.mk p k true) (r, onlyAt p 1) ∧ runs (Fr.mk p k true) (r, -onlyAt p 1) ∧
      ¬ runs (Fr.mk p k true) (r, onlyAt p 1 + -onlyAt p 1) := by
  have h1 : onlyAt p 1 p = 1 := if_pos rfl
  refine ⟨?_, ?_, ?_⟩
  · show MarkWorld.SideOpen true (onlyAt p 1 p)
    rw [h1]
    exact Or.inl (by decide)
  · show MarkWorld.SideOpen true ((-onlyAt p 1) p)
    rw [Pi.neg_apply, h1]
    exact Or.inl (by decide)
  · show ¬ MarkWorld.SideOpen true ((onlyAt p 1 + -onlyAt p 1) p)
    rw [add_neg_cancel]
    rintro (h | h) <;> exact h rfl

end APFSib.MobiusOccupant.GridSideBySide
